-- Prove2me | Theorems.hex_bf.hex_9f.Thm_GlobalTheory_formalFibre_isReduced_of_field
-- name    : GlobalTheory.formalFibre_isReduced_of_field
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:39:15.430296+00:00
-- url     : https://prove2.me/theorems/bf9f5541-219b-571a-a816-009534373836
-- title:
--   Global Theory: formal Fibre is Reduced of field
-- statement:
--   The Global Theory construction uses the formal Fibre is Reduced of field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalFibreIsReducedOfField.lean#L45-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalFibreIsReducedOfField.lean#L45-L74

import Mathlib
import Definitions.hex_30.hex_2c.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_RegDom
import Definitions.hex_87.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalFibreIsRegularRingEssFiniteTypeInt
import Definitions.hex_9b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalFibreIsReducedOfField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
open GlobalTheory

theorem GlobalTheory.formalFibre_isReduced_of_field :
    ∀ (A L : Type) [CommRing A] [IsLocalRing A] [Algebra.EssFiniteType ℤ A] [Field L] [Algebra A L],
      IsReduced (AdicCompletion (maximalIdeal A) A ⊗[A] L) := by sorry
