-- Prove2me | Theorems.hex_ac.hex_44.Thm_GlobalTheory_KA_TameUnr_sum_ite_fibre
-- name    : GlobalTheory.KA.TameUnr.sum_ite_fibre
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T13:07:24.922217+00:00
-- url     : https://prove2.me/theorems/ac449f1f-634a-5da6-8e2c-6c18ff8be550
-- title:
--   Tame Unr: sum ite fibre
-- statement:
--   The Tame Unr construction uses the sum ite fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TameShapiroSystemLimitUnramifiedAwayFromL.lean#L117-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TameShapiroSystemLimitUnramifiedAwayFromL.lean#L117-L123

import Mathlib
import Definitions.hex_54.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ShCocOn
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLocallyConstantCycMod
import Definitions.hex_1d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnivNormUnramOfOrderOf
import Definitions.hex_17.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TameShapiroSystemLimitUnramifiedAwayFromL
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_83.hex_99.Thm_GlobalTheory_DiscrJacobianBlocks_sum_ite_fibre

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.KA
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.KA GlobalTheory.KA.TameUnr
open GlobalTheory.KA.UnivNorm

theorem GlobalTheory.KA.TameUnr.sum_ite_fibre {X Y M : Type} [Fintype X] [Fintype Y] [DecidableEq X] [AddCommMonoid M] (π : Y → X) (p : X → Prop)
    [DecidablePred p] (f : Y → M) :
    ∑ x, (if p x then ∑ y ∈ Finset.univ.filter (fun y => π y = x), f y else 0) = ∑ y, if p (π y) then f y else 0 := by sorry
