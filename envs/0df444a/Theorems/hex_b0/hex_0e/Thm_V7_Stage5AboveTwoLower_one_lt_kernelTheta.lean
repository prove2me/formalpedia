-- Prove2me | Theorems.hex_b0.hex_0e.Thm_V7_Stage5AboveTwoLower_one_lt_kernelTheta
-- name    : V7.Stage5AboveTwoLower.one_lt_kernelTheta
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:46:25.183452+00:00
-- url     : https://prove2.me/theorems/b00e3ea3-fdf8-4b74-836c-f4dc569748f4
-- title:
--   Stage5 Above Two Lower: one lt kernel Theta
-- statement:
--   The Stage5 Above Two Lower construction uses the one lt kernel Theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLower/Parameters.lean#L27-L33
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLower/Parameters.lean#L27-L33

import Definitions.hex_8d.hex_89.Def_V7_LowerBoundStatements
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_b5.hex_c9.Def_V7_Proofs_Stage5AboveTwoLower_Parameters
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower

theorem V7.Stage5AboveTwoLower.one_lt_kernelTheta {p : ℝ} {d : ℕ} (hp : 2 < p) (hd : 2 ≤ d) :
    1 < kernelTheta p d := by sorry
