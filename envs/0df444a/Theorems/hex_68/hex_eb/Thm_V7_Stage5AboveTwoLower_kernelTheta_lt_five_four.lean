-- Prove2me | Theorems.hex_68.hex_eb.Thm_V7_Stage5AboveTwoLower_kernelTheta_lt_five_four
-- name    : V7.Stage5AboveTwoLower.kernelTheta_lt_five_four
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:46:46.447966+00:00
-- url     : https://prove2.me/theorems/68eb09f6-5de4-455e-ba8f-2d19a1658ffa
-- title:
--   Stage5 Above Two Lower: kernel Theta lt five four
-- statement:
--   The Stage5 Above Two Lower construction uses the kernel Theta lt five four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLower/Parameters.lean#L55-L64
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLower/Parameters.lean#L55-L64

import Definitions.hex_8d.hex_89.Def_V7_LowerBoundStatements
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_b5.hex_c9.Def_V7_Proofs_Stage5AboveTwoLower_Parameters
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower

theorem V7.Stage5AboveTwoLower.kernelTheta_lt_five_four {p : ℝ} {d : ℕ}
    (hp : 2 < p) (hd : 2 ≤ d) :
    kernelTheta p d < 5 / 4 := by sorry
