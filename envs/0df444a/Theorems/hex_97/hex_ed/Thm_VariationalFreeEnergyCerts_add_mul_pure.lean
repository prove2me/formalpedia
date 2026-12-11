-- Prove2me | Theorems.hex_97.hex_ed.Thm_VariationalFreeEnergyCerts_add_mul_pure
-- name    : VariationalFreeEnergyCerts.add_mul_pure
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T23:35:32.764105+00:00
-- url     : https://prove2.me/theorems/97ed5c80-e864-5948-aa8c-9114ca452ba7
-- title:
--   Add mul pure (ARR-2026-784X6XTEQS9EQ96Z)
-- statement:
--   Formalized theorem `VariationalFreeEnergyCerts.add_mul_pure` from **Exact All-Coupling Variational Free-Energy Enclosures, (d-1)-Ladder Holder Upper Bounds, Axial-Gauge Gibbs-Bogoliubov Lower Bounds, and Plaquette Brackets in d-Dimensional Lattice Yang-Mills Theory** (`ARR-2026-784X6XTEQS9EQ96Z`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/VariationalFreeEnergyCerts.lean` (`ARR-2026-784X6XTEQS9EQ96Z`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-Coupling Variational Free-Energy Enclosures, (d-1)-Ladder Holder Upper Bounds, Axial-Gauge Gibbs-Bogoliubov Lower Bounds, and Plaquette Brackets in d-", AIRR.SCIENCE record ARR-2026-784X6XTEQS9EQ96Z, https://airr.science/papers/ARR-2026-784X6XTEQS9EQ96Z/ (DOI: 10.5281/zenodo.24653413) — src/lean/VariationalFreeEnergyCerts.lean#L41-L53

import Definitions.hex_1d.hex_4b.Def_VariationalFreeEnergyCerts_9EQ96Z

open VariationalFreeEnergyCerts

theorem VariationalFreeEnergyCerts.add_mul_pure (a b c : Nat) : (a + b) * c = a * c + b * c := by sorry
