-- Prove2me | Theorems.hex_75.hex_04.Thm_V7_Stage5AboveTwoLower_two_mul_kernelTheta_lt_kernelR0
-- name    : V7.Stage5AboveTwoLower.two_mul_kernelTheta_lt_kernelR0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:47:22.48524+00:00
-- url     : https://prove2.me/theorems/75048f28-681e-4c0f-a16d-6cfbc4717069
-- title:
--   Stage5 Above Two Lower: two mul kernel Theta lt kernel R0
-- statement:
--   The Stage5 Above Two Lower construction uses the two mul kernel Theta lt kernel R0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLower/Parameters.lean#L35-L53
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLower/Parameters.lean#L35-L53

import Definitions.hex_8d.hex_89.Def_V7_LowerBoundStatements
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_b5.hex_c9.Def_V7_Proofs_Stage5AboveTwoLower_Parameters
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower

theorem V7.Stage5AboveTwoLower.two_mul_kernelTheta_lt_kernelR0 {p : ℝ} {d : ℕ}
    (hp : 2 < p) (hd : 2 ≤ d) :
    2 * kernelTheta p d < kernelR0 p d := by sorry
