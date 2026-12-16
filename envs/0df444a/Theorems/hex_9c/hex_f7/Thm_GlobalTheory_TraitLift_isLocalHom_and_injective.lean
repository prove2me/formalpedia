-- Prove2me | Theorems.hex_9c.hex_f7.Thm_GlobalTheory_TraitLift_isLocalHom_and_injective
-- name    : GlobalTheory.TraitLift.isLocalHom_and_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:55:36.709267+00:00
-- url     : https://prove2.me/theorems/9cf71be7-dda2-5152-b741-c04be85a4b57
-- title:
--   Trait Lift: is Local Hom and injective
-- statement:
--   The Trait Lift construction uses the is Local Hom and injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLiftAdicCompletion.lean#L37-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLiftAdicCompletion.lean#L37-L49

import Mathlib
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_28.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowNotMemMaximalIdealPowSucc
import Definitions.hex_9b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalFibreIsReducedOfField
import Definitions.hex_a7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftAdicCompletion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Poinc.Eq8
open scoped TensorProduct
open GlobalTheory GlobalTheory.TraitLift

theorem GlobalTheory.TraitLift.isLocalHom_and_injective {V V' : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing V'] [IsDomain V'] (h : V →+* V') (hh : ∀ ϖ : V, Irreducible ϖ → Irreducible (h ϖ)) :
    Function.Injective h ∧ IsLocalHom h := by sorry
