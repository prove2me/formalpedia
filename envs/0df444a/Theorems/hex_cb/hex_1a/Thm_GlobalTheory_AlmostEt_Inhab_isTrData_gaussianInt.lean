-- Prove2me | Theorems.hex_cb.hex_1a.Thm_GlobalTheory_AlmostEt_Inhab_isTrData_gaussianInt
-- name    : GlobalTheory.AlmostEt.Inhab.isTrData_gaussianInt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:38:07.126095+00:00
-- url     : https://prove2.me/theorems/cb1a7a32-10ae-4c15-8e36-d413d0f6081f
-- title:
--   Inhab: is Tr Data gaussian Int
-- statement:
--   The Inhab construction uses the is Tr Data gaussian Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotIsTrDataGaussianIntOne.lean#L139-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotIsTrDataGaussianIntOne.lean#L139-L154

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AlmostEt GlobalTheory.AlmostEt.Inhab

theorem GlobalTheory.AlmostEt.Inhab.isTrData_gaussianInt :
    IsTrData (⊥ : Subalgebra ℤ GaussianInt) ⊤ (fun x => x + star x)
      ![1, ⟨0, 1⟩] ![1, ⟨0, -1⟩] 2 := by sorry
