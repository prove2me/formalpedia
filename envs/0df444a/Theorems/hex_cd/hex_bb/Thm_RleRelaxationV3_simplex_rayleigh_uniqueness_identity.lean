-- Prove2me | Theorems.hex_cd.hex_bb.Thm_RleRelaxationV3_simplex_rayleigh_uniqueness_identity
-- name    : RleRelaxationV3.simplex_rayleigh_uniqueness_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T06:55:58.875157+00:00
-- url     : https://prove2.me/theorems/cdbb8db3-f29d-5ed6-902d-e48f70b15649
-- title:
--   Simplex rayleigh uniqueness identity: Theorem 23 (Exact Rayleigh-Quotient Uniqueness Identity for `(p1, p2, p3)` in Theorem 4.2):
-- statement:
--   Theorem 23 (Exact Rayleigh-Quotient Uniqueness Identity for `(p1, p2, p3)` in Theorem 4.2):
--       For any rational weights `p1, p2, p3` summing to `25/34`, the compressed Rayleigh numerator
--       `simplexRayleighNum p1 p2 p3` satisfies `>= (9/34)*(25/34) = 225/1156` (so dividing by
--       `S = 25/34` gives `>= 9/34`), with equality iff `p1 = 25/102`, `p2 = 25/102`, `p3 = 25/102`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RleRelaxationV3.simplex_rayleigh_uniqueness_identity` from `src/lean/RleRelaxationV3.lean` (`ARR-2026-3RH54K4NC58MRSX3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Relaxation Optima, Global Two-Parameter Torus Bounds, Simplex Reweighting to 25/34, and Rational Clarke Stationarity on U(6)^3 for Four-Basis Quantum Meas", AIRR.SCIENCE record ARR-2026-3RH54K4NC58MRSX3, https://airr.science/papers/ARR-2026-3RH54K4NC58MRSX3/ (DOI: 10.5281/zenodo.24659616) — src/lean/RleRelaxationV3.lean#L803-L867

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem RleRelaxationV3.simplex_rayleigh_uniqueness_identity (p1 p2 p3 : Q)
    (hsum : qEq (qAdd (qAdd p1 p2) p3) ⟨25, 34, by decide⟩) :
    qLe ⟨225, 1156, by decide⟩ (simplexRayleighNum p1 p2 p3) ∧
    (qEq ⟨225, 1156, by decide⟩ (simplexRayleighNum p1 p2 p3) →
      qEq p1 ⟨25, 102, by decide⟩ ∧ qEq p2 ⟨25, 102, by decide⟩ ∧ qEq p3 ⟨25, 102, by decide⟩) := by sorry
