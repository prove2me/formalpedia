-- Prove2me | Theorems.hex_7b.hex_14.Thm_O3_euclideanInterpolationGuard_holds_of_le
-- name    : O3.euclideanInterpolationGuard_holds_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:49:37.862805+00:00
-- url     : https://prove2.me/theorems/7b142dc7-b9da-4f1a-9380-09d43cb00a19
-- title:
--   O3: euclidean Interpolation Guard holds of le
-- statement:
--   If `L ≤ M`, every ordered finite-data interpolation guard passes.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage10EuclideanGuards.lean#L95-L110
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage10EuclideanGuards.lean#L95-L110

import Definitions.hex_eb.hex_e9.Def_O3_Stage8EuclideanGap
import Definitions.hex_02.hex_f5.Def_O3_Stage9FiniteDataOGMG
import Definitions.hex_65.hex_f4.Def_O3_Stage10EuclideanGuards
set_option autoImplicit true
open O3

theorem O3.euclideanInterpolationGuard_holds_of_le
    {d : ℕ} (P : AdmissibleInstance d 2) {M : ℝ}
    (hM : 0 < M) (hLM : P.L ≤ M) (x y : Vec d) :
    (interpolationGuard (P.f x) (P.f y)
      (pairing (P.grad y) (x - y))
      ((lpNorm 2 (P.grad x - P.grad y)) ^ (2 : ℕ)) M).Holds := by sorry
