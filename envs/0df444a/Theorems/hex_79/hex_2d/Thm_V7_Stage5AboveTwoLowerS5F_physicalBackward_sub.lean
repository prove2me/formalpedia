-- Prove2me | Theorems.hex_79.hex_2d.Thm_V7_Stage5AboveTwoLowerS5F_physicalBackward_sub
-- name    : V7.Stage5AboveTwoLowerS5F.physicalBackward_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T20:10:58.201178+00:00
-- url     : https://prove2.me/theorems/792d2e3c-b588-508b-8a4d-2ca049b76ed3
-- title:
--   Stage5 Above Two Lower S5 F: physical Backward sub
-- statement:
--   The Stage5 Above Two Lower S5 F construction uses the physical Backward sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/PhysicalAnalytic.lean#L80-L84
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/PhysicalAnalytic.lean#L80-L84

import Definitions.hex_d7.hex_08.Def_V7_Proofs_Stage5AboveTwoLowerS5F_PhysicalScaling
import Mathlib.Data.Real.Pointwise
import Definitions.hex_a0.hex_63.Def_V7_Proofs_Stage5AboveTwoLowerS5F_PhysicalAnalytic
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F
open scoped Pointwise

theorem V7.Stage5AboveTwoLowerS5F.physicalBackward_sub (x0 : Point d) (R rT : ℝ) (x y : Point d) :
    physicalBackward x0 R rT x - physicalBackward x0 R rT y =
      (rT / R) • (x - y) := by sorry
