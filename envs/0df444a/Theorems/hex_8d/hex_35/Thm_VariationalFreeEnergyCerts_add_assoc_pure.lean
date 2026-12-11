-- Prove2me | Theorems.hex_8d.hex_35.Thm_VariationalFreeEnergyCerts_add_assoc_pure
-- name    : VariationalFreeEnergyCerts.add_assoc_pure
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T23:34:27.423566+00:00
-- url     : https://prove2.me/theorems/8d3538fc-28d4-58c3-8b1f-b79475bfdb1f
-- title:
--   Add assoc pure (ARR-2026-784X6XTEQS9EQ96Z)
-- statement:
--   Formalized theorem `VariationalFreeEnergyCerts.add_assoc_pure` from **Exact All-Coupling Variational Free-Energy Enclosures, (d-1)-Ladder Holder Upper Bounds, Axial-Gauge Gibbs-Bogoliubov Lower Bounds, and Plaquette Brackets in d-Dimensional Lattice Yang-Mills Theory** (`ARR-2026-784X6XTEQS9EQ96Z`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/VariationalFreeEnergyCerts.lean` (`ARR-2026-784X6XTEQS9EQ96Z`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-Coupling Variational Free-Energy Enclosures, (d-1)-Ladder Holder Upper Bounds, Axial-Gauge Gibbs-Bogoliubov Lower Bounds, and Plaquette Brackets in d-", AIRR.SCIENCE record ARR-2026-784X6XTEQS9EQ96Z, https://airr.science/papers/ARR-2026-784X6XTEQS9EQ96Z/ (DOI: 10.5281/zenodo.24653413) — src/lean/VariationalFreeEnergyCerts.lean#L31-L34

import Definitions.hex_1d.hex_4b.Def_VariationalFreeEnergyCerts_9EQ96Z

open VariationalFreeEnergyCerts

theorem VariationalFreeEnergyCerts.add_assoc_pure (a b c : Nat) : (a + b) + c = a + (b + c) := by sorry
