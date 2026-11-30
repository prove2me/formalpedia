-- Prove2me | Theorems.hex_4d.hex_c5.Thm_GroundTheory_LocalField_restrictAut_restrictAut
-- name    : GroundTheory.LocalField.restrictAut_restrictAut
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:11:40.974078+00:00
-- url     : https://prove2.me/theorems/4dc58efe-b485-4f83-81f0-9ad9fced9d83
-- title:
--   Local Field: restrict Aut restrict Aut
-- statement:
--   The Local Field construction uses the restrict Aut restrict Aut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTowerMaps.lean#L41-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTowerMaps.lean#L41-L45

import Mathlib
import Definitions.hex_18.hex_99.Def_GroundTheory_LocalFields_LubinTatePrimitive
import Definitions.hex_5a.hex_b4.Def_GroundTheory_LocalFields_LubinTateTowerMaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IntermediateField
open GroundTheory GroundTheory.LocalField
open ValuativeRel
variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

theorem GroundTheory.LocalField.restrictAut_restrictAut {E F G : IntermediateField K Ω} (h₁ : F ≤ E) (h₂ : G ≤ F)
    [Normal K F] [Normal K G] (σ : E ≃ₐ[K] E) :
    restrictAut h₂ (restrictAut h₁ σ) = restrictAut (h₂.trans h₁) σ := by sorry
