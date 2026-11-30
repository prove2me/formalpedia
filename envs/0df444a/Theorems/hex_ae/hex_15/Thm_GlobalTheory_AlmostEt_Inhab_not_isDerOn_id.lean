-- Prove2me | Theorems.hex_ae.hex_15.Thm_GlobalTheory_AlmostEt_Inhab_not_isDerOn_id
-- name    : GlobalTheory.AlmostEt.Inhab.not_isDerOn_id
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:38:40.368932+00:00
-- url     : https://prove2.me/theorems/ae15f68d-85bf-4d75-a631-b33d2868226c
-- title:
--   Inhab: not is Der On id
-- statement:
--   The Inhab construction uses the not is Der On id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotIsTrDataGaussianIntOne.lean#L117-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotIsTrDataGaussianIntOne.lean#L117-L120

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

theorem GlobalTheory.AlmostEt.Inhab.not_isDerOn_id :
    ¬ IsDerOn (⊤ : Subalgebra ℚ (Polynomial ℚ)) (id : Polynomial ℚ → Polynomial ℚ) := by sorry
