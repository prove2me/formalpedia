-- Prove2me | Theorems.hex_73.hex_aa.Thm_VariationalFreeEnergyCerts_ladder_holder_strictly_sharper
-- name    : VariationalFreeEnergyCerts.ladder_holder_strictly_sharper
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T23:34:47.095267+00:00
-- url     : https://prove2.me/theorems/73aabd76-1aac-5a78-ae8c-24a78838907d
-- title:
--   Ladder holder strictly sharper: Exact improvement factor of (d-1)-ladder Holder over naive C(d,2)-orientation Holder:
-- statement:
--   Exact improvement factor of (d-1)-ladder Holder over naive C(d,2)-orientation Holder:
--       for every d >= 3, d - 1 < C(d, 2) (equivalently 2*(d - 1) < d*(d - 1)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `VariationalFreeEnergyCerts.ladder_holder_strictly_sharper` from `src/lean/VariationalFreeEnergyCerts.lean` (`ARR-2026-784X6XTEQS9EQ96Z`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-Coupling Variational Free-Energy Enclosures, (d-1)-Ladder Holder Upper Bounds, Axial-Gauge Gibbs-Bogoliubov Lower Bounds, and Plaquette Brackets in d-", AIRR.SCIENCE record ARR-2026-784X6XTEQS9EQ96Z, https://airr.science/papers/ARR-2026-784X6XTEQS9EQ96Z/ (DOI: 10.5281/zenodo.24653413) — src/lean/VariationalFreeEnergyCerts.lean#L97-L104

import Definitions.hex_1d.hex_4b.Def_VariationalFreeEnergyCerts_9EQ96Z

open VariationalFreeEnergyCerts

theorem VariationalFreeEnergyCerts.ladder_holder_strictly_sharper (m : Nat) :
    2 * (m + 2) < (m + 3) * (m + 2) := by sorry
