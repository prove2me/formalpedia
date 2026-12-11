-- Prove2me | Theorems.hex_85.hex_e6.Thm_VariationalFreeEnergyCerts_two_mul_triSum
-- name    : VariationalFreeEnergyCerts.two_mul_triSum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T23:35:52.004518+00:00
-- url     : https://prove2.me/theorems/85e6d9e2-1ea0-568e-9bc0-408d936e1049
-- title:
--   Two mul tri Sum (ARR-2026-784X6XTEQS9EQ96Z)
-- statement:
--   Formalized theorem `VariationalFreeEnergyCerts.two_mul_triSum` from **Exact All-Coupling Variational Free-Energy Enclosures, (d-1)-Ladder Holder Upper Bounds, Axial-Gauge Gibbs-Bogoliubov Lower Bounds, and Plaquette Brackets in d-Dimensional Lattice Yang-Mills Theory** (`ARR-2026-784X6XTEQS9EQ96Z`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/VariationalFreeEnergyCerts.lean` (`ARR-2026-784X6XTEQS9EQ96Z`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-Coupling Variational Free-Energy Enclosures, (d-1)-Ladder Holder Upper Bounds, Axial-Gauge Gibbs-Bogoliubov Lower Bounds, and Plaquette Brackets in d-", AIRR.SCIENCE record ARR-2026-784X6XTEQS9EQ96Z, https://airr.science/papers/ARR-2026-784X6XTEQS9EQ96Z/ (DOI: 10.5281/zenodo.24653413) — src/lean/VariationalFreeEnergyCerts.lean#L66-L89

import Definitions.hex_1d.hex_4b.Def_VariationalFreeEnergyCerts_9EQ96Z

open VariationalFreeEnergyCerts

theorem VariationalFreeEnergyCerts.two_mul_triSum (n : Nat) : triSum n * 2 = n * (n + 1) := by sorry
