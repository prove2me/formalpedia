-- Prove2me | Theorems.hex_a0.hex_28.Thm_V7_Stage1E03_legacyInstance_x0
-- name    : V7.Stage1E03.legacyInstance_x0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:34:34.308107+00:00
-- url     : https://prove2.me/theorems/a0284951-ee01-405f-abff-9921e9d50e40
-- title:
--   Stage1 E03: legacy Instance x0
-- statement:
--   The Stage1 E03 construction uses the legacy Instance x0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Semantics.lean#L92-L95
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Semantics.lean#L92-L95

import Definitions.hex_1a.hex_70.Def_V7_Proofs_Stage1E03_Correctness
import Definitions.hex_94.hex_91.Def_V7_Proofs_Stage1E03_Semantics
set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.semanticsPropDecidable

theorem V7.Stage1E03.legacyInstance_x0 (inst : PositiveInstance 2 d x0)
    (eps : ℝ) (heps : 0 < eps)
    (hG : eps < lpNorm 2 (inst.oracle.gradient x0)) :
    (legacyInstance inst eps heps hG).x0 = x0 := by sorry

attribute [defeq] V7.Stage1E03.legacyInstance_x0
