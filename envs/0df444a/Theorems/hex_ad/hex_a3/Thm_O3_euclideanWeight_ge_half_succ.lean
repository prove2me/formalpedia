-- Prove2me | Theorems.hex_ad.hex_a3.Thm_O3_euclideanWeight_ge_half_succ
-- name    : O3.euclideanWeight_ge_half_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:25:31.210585+00:00
-- url     : https://prove2.me/theorems/ada32e31-9def-5419-9cc4-24ece20305e5
-- title:
--   O3: euclidean Weight ge half succ
-- statement:
--   A convenient lower bound on the next weight implied by a quadratic lower
--   bound on the current cumulative weight.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage8EuclideanWeights.lean#L58-L71
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage8EuclideanWeights.lean#L58-L71

import Definitions.hex_f9.hex_af.Def_O3_Euclidean
import Definitions.hex_6a.hex_70.Def_O3_Stage8EuclideanWeights
set_option autoImplicit true
open O3

theorem O3.euclideanWeight_ge_half_succ {k : ℕ}
    (hA : ((k : ℝ) + 1) ^ 2 / 4 ≤ euclideanA k) :
    ((k : ℝ) + 2) / 2 ≤ euclideanWeight (euclideanA k) := by sorry
