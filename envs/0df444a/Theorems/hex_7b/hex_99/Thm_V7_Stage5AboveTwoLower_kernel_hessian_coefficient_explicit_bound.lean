-- Prove2me | Theorems.hex_7b.hex_99.Thm_V7_Stage5AboveTwoLower_kernel_hessian_coefficient_explicit_bound
-- name    : V7.Stage5AboveTwoLower.kernel_hessian_coefficient_explicit_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:38:14.034085+00:00
-- url     : https://prove2.me/theorems/7b99a67a-314c-476e-9a2b-e8d5c6693b12
-- title:
--   Stage5 Above Two Lower: kernel hessian coefficient explicit bound
-- statement:
--   The Stage5 Above Two Lower construction uses the kernel hessian coefficient explicit bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLower/Parameters.lean#L74-L94
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLower/Parameters.lean#L74-L94

import Definitions.hex_8d.hex_89.Def_V7_LowerBoundStatements
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_b5.hex_c9.Def_V7_Proofs_Stage5AboveTwoLower_Parameters
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower

theorem V7.Stage5AboveTwoLower.kernel_hessian_coefficient_explicit_bound {p : ℝ} {d : ℕ}
    (hp : 2 < p) (hd : 2 ≤ d) :
    4 * kernelTheta p d * (kernelR0 p d - 1) ≤
      (if p ≤ 3 * Real.log d then 5 * p
       else 15 * Real.exp (2 / 3) * Real.log d) := by sorry
