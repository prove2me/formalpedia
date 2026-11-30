-- Prove2me | Theorems.hex_69.hex_0c.Thm_V7_Stage2Resume_endpointCoefficient_le_constant
-- name    : V7.Stage2Resume.endpointCoefficient_le_constant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:54:22.615572+00:00
-- url     : https://prove2.me/theorems/690c15f3-34e2-57d0-9d71-40d42392fc88
-- title:
--   Stage2 Resume: endpoint Coefficient le constant
-- statement:
--   The Stage2 Resume construction uses the endpoint Coefficient le constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage2Resume/Positivity.lean#L58-L76
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage2Resume/Positivity.lean#L58-L76

import Definitions.hex_4c.hex_0d.Def_V7_Proofs_Stage2_Controller
import Definitions.hex_c1.hex_02.Def_V7_Proofs_Stage2Resume_Positivity
set_option autoImplicit true
open V7
open V7.Stage2Resume
open scoped BigOperators

theorem V7.Stage2Resume.endpointCoefficient_le_constant {a : ℝ} (ha : 0 < a)
    (hale : a ≤ 1) :
    ((2 : ℝ) ^ a / (1 - (2 : ℝ) ^ (-a))) ^ (2 : ℕ) ≤
      amortizationConstant a := by sorry
