-- Prove2me | Theorems.hex_d2.hex_4a.Thm_V7_Stage1E03_horizon_real_ge
-- name    : V7.Stage1E03.horizon_real_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:06:41.048766+00:00
-- url     : https://prove2.me/theorems/d24a2df8-7407-4496-a8ef-010d978b24cd
-- title:
--   Stage1 E03: horizon real ge
-- statement:
--   The Stage1 E03 construction uses the horizon real ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Machine.lean#L127-L129
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Machine.lean#L127-L129

import Definitions.hex_86.hex_d9.Def_V7_Proofs_Euclidean
import Definitions.hex_65.hex_f4.Def_O3_Stage10EuclideanGuards
import Definitions.hex_39.hex_0c.Def_V7_Proofs_Stage1E03_Machine
set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.e03PropDecidable

theorem V7.Stage1E03.horizon_real_ge (eps M D : ℝ) :
    2 * Real.sqrt (M * D / eps) ≤ (horizon eps M D : ℝ) := by sorry
