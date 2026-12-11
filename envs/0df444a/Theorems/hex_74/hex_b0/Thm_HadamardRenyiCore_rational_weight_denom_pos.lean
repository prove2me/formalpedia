-- Prove2me | Theorems.hex_74.hex_b0.Thm_HadamardRenyiCore_rational_weight_denom_pos
-- name    : HadamardRenyiCore.rational_weight_denom_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:35:11.43302+00:00
-- url     : https://prove2.me/theorems/74b0e843-5a4c-569d-9bc4-58ce073bff22
-- title:
--   Rational weight denom pos: Theorem 15: Exact global strict positivity of the degree-2 rational decoupling denominator
-- statement:
--   Theorem 15: Exact global strict positivity of the degree-2 rational decoupling denominator
--       8 q^2 (D^2 - (a/q) t D + 2 t^2) = (4 q t - a D)^2 + (8 q^2 - a^2) D^2 > 0 whenever a^2 < 8 q^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HadamardRenyiCore.rational_weight_denom_pos` from `src/lean/HadamardRenyiCore.lean` (`ARR-2026-0HWK09032Q996SP0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Symmetric Renyi Entropic Uncertainty for Complex Hadamard Matrices: Hermite-l1 Concentration Envelopes, Mobius Symmetrization, and the Anomalous First-Order Pha", AIRR.SCIENCE record ARR-2026-0HWK09032Q996SP0, https://airr.science/papers/ARR-2026-0HWK09032Q996SP0/ (DOI: 10.5281/zenodo.24641754) — src/lean/HadamardRenyiCore.lean#L499-L520

import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem HadamardRenyiCore.rational_weight_denom_pos (a q t D : Int) (_hq : 0 < q) (hD : 0 < D)
    (ha : a * a < 8 * (q * q)) :
    0 < 8 * ((q * q) * (D * D)) - 8 * ((a * D) * (q * t)) + 16 * ((q * q) * (t * t)) := by sorry
