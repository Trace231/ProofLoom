# Release scope

ProofLoom is maintained by **Melon Group · PKU CMLR**.

This repository distributes 40 [Lean formalization projects](../formalizations/CATALOG.md),
the canonical SOptLib library, dependency locks, and source verification tools.
The [manifest](../formalizations/manifest.json) lists structured JSON specifications
for 35 projects under `source_inputs`. These specifications trace the formal
statements to their mathematical inputs.

Selected paper figures and reported results appear in the README and
[paper notes](PAPER.md).

Each Lean project includes its exact local library closure. Project-local library
versions are retained alongside the canonical library.

Verification reports record the checked source hashes, pinned dependencies, and
check provenance. [TRUST.md](TRUST.md) describes the formal statements, explicit
assumptions, and source-target coverage.

Original project contributions are released under the [MIT License](../LICENSE).
Third-party sources and dependencies retain their own terms and attribution; see
[third-party notices](../THIRD_PARTY_NOTICES.md).
