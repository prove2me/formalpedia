-- Prove2me | Theorems.hex_a7.hex_26.Thm_P2M_GaussianSobolev_mollify_dist_le_of_lipschitz__0119ffd1fd8a
-- name    : P2M_GaussianSobolev_mollify_dist_le_of_lipschitz__0119ffd1fd8a
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:25:16.422598+00:00
-- url     : https://prove2.me/theorems/a726d12a-729f-54dc-9a08-e5aec9154515
-- title:
--   P2 M Gaussian Sobolev mollify dist le of lipschitz  0119ffd1fd8a: P2 M Gaussian Sobolev mollify dist le of lipschitz  0119ffd1fd8a
-- statement:
--   **Corollary (Explicit O(ε) Rate)**: Mollification error is O(ε) with explicit constants.
--
--   Combines the general bound with the first moment estimate to give:
--     dist(f_ε(x), f(x)) ≤ L · ε · √n
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/LipschitzMollification.lean#L228-L236
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/LipschitzMollification.lean#L228-L236

import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Topology Convolution
open GaussianSobolev
variable {n : ℕ}

theorem P2M_GaussianSobolev_mollify_dist_le_of_lipschitz__0119ffd1fd8a {f : E n → ℝ} {L : ℝ≥0} {ε : ℝ}
    (hε : 0 < ε) (hf : LipschitzWith L f) (x : E n) :
    dist (mollify ε f x) (f x) ≤ L * ε * Real.sqrt n := by sorry

alias «GaussianSobolev».«mollify_dist_le_of_lipschitz'» := P2M_GaussianSobolev_mollify_dist_le_of_lipschitz__0119ffd1fd8a
