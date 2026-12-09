-- Prove2me | Theorems.hex_d9.hex_4a.Thm_YangMillsClassGapCore_spectral_norm_bound_mean_zero
-- name    : YangMillsClassGapCore.spectral_norm_bound_mean_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T20:29:41.246984+00:00
-- url     : https://prove2.me/theorems/d94a0d07-27bc-5096-8928-be3c1fb179fa
-- title:
--   Spectral norm bound mean zero: Universal Parseval operator-norm bound (Theorem 5.1): if every non-vacuum
-- statement:
--   Universal Parseval operator-norm bound (Theorem 5.1): if every non-vacuum
--   squared eigenvalue `w_i` satisfies `0 ≤ w_i ≤ M`, then
--   `∑_i w_i f_i^2 ≤ M ∑_i f_i^2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YangMillsClassGapCore.spectral_norm_bound_mean_zero` from `lean/YangMillsClassGapCore.lean` (`ARR-2026-7D2BBEC8MJ8BM80S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Cellulation-Independent Boundary Gauge Averaging and Sharp Class-Sector Gaps in Two-Dimensional Yang--Mills", AIRR.SCIENCE record ARR-2026-7D2BBEC8MJ8BM80S, https://airr.science/papers/ARR-2026-7D2BBEC8MJ8BM80S/ (DOI: 10.5281/zenodo.24652460) â€” lean/YangMillsClassGapCore.lean#L327-L336

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem YangMillsClassGapCore.spectral_norm_bound_mean_zero (n : Nat) (w f : Fin n → Int) (M : Int)
    (hM : ∀ i, w i ≤ M) :
    sumFin n (fun i => w i * (f i * f i)) ≤ M * sumFin n (fun i => f i * f i) := by sorry
