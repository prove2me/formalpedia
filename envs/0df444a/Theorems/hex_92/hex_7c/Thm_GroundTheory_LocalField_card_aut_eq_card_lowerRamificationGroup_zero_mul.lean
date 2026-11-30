-- Prove2me | Theorems.hex_92.hex_7c.Thm_GroundTheory_LocalField_card_aut_eq_card_lowerRamificationGroup_zero_mul
-- name    : GroundTheory.LocalField.card_aut_eq_card_lowerRamificationGroup_zero_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:53:09.400941+00:00
-- url     : https://prove2.me/theorems/927c66aa-54b1-52a1-9e72-26c72285d0f8
-- title:
--   Local Field: card aut eq card lower Ramification Group zero mul
-- statement:
--   The Local Field construction uses the card aut eq card lower Ramification Group zero mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductor.lean#L156-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductor.lean#L156-L159

import Mathlib
import Definitions.hex_2a.hex_25.Def_GroundTheory_LocalFields_DifferentGalois
import Definitions.hex_c1.hex_b6.Def_GroundTheory_LocalFields_ArtinConductor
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
open GroundTheory GroundTheory.LocalField
open ValuativeRel Module Representation
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem GroundTheory.LocalField.card_aut_eq_card_lowerRamificationGroup_zero_mul [IsGalois K L] :
    Nat.card (L ≃ₐ[K] L) = Nat.card (lowerRamificationGroup K L 0) * residueDegree K L := by sorry
