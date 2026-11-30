-- Prove2me | Theorems.hex_d0.hex_93.Thm_O3_euclideanA_quadratic_lower
-- name    : O3.euclideanA_quadratic_lower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:25:21.741808+00:00
-- url     : https://prove2.me/theorems/d0937890-6d4d-4f33-acba-936f280f020e
-- title:
--   O3: euclidean A quadratic lower
-- statement:
--   Exact source denominator growth: for every nonzero horizon,
--   `Aₘ ≥ (m+1)²/4`.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage8EuclideanWeights.lean#L75-L84
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage8EuclideanWeights.lean#L75-L84

import Definitions.hex_f9.hex_af.Def_O3_Euclidean
import Definitions.hex_6a.hex_70.Def_O3_Stage8EuclideanWeights
set_option autoImplicit true
open O3

theorem O3.euclideanA_quadratic_lower {m : ℕ} (hm : 1 ≤ m) :
    ((m : ℝ) + 1) ^ 2 / 4 ≤ euclideanA m := by sorry
