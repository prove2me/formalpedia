-- Prove2me | Theorems.hex_aa.hex_11.Thm_PositivityTheory_Rg_DzCount_TameWeilRepresentationIrreducibility_mem_of_tame_generator_frobenius
-- name    : PositivityTheory.Rg.DzCount.TameWeilRepresentationIrreducibility.mem_of_tame_generator_frobenius
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:12:23.491518+00:00
-- url     : https://prove2.me/theorems/aa117898-fb1f-59b2-800c-d42733ac5f0e
-- title:
--   Tame Weil Representation Irreducibility: mem of tame generator frobenius
-- statement:
--   The Tame Weil Representation Irreducibility construction uses the mem of tame generator frobenius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GaloisPermutationReps/SubquotientEquivalence/MemOfTameGeneratorFrobenius.lean#L35-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GaloisPermutationReps/SubquotientEquivalence/MemOfTameGeneratorFrobenius.lean#L35-L66

import Mathlib
import Definitions.hex_13.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_IsTypeMap
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_65.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTameGenAt
import Definitions.hex_01.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationApplyOfWild
import Definitions.hex_0c.hex_29.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_MemOfTameGeneratorFrobenius
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.DzCount
open PositivityTheory.Rg.DzCount.TameWeilRepresentationIrreducibility
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
variable [IsAlgClosure E Ω] {h : IsPlaceOver A w}

theorem PositivityTheory.Rg.DzCount.TameWeilRepresentationIrreducibility.mem_of_tame_generator_frobenius {M : Type*} [Monoid M] (f : Weil h →* M) (hf : GlobalTheory.WeilDeligne.IsSmooth f)
    (hw : ∀ σ : Weil h, (σ : G E Ω) ∈ GlobalTheory.WeilDeligne.Wild E A → f σ = 1)
    {γ0 : G E Ω} (hγ : Formalism.BasicNotions.TameGenAt A γ0) {φ : Weil h} (hφ : deg φ = -1)
    (S : Subgroup (Weil h)) (hS : ∀ σ, f σ = 1 → σ ∈ S)
    (h1 : (⟨γ0, GlobalTheory.WeilDeligne.Ine_le_Weil h hγ.1⟩ : Weil h) ∈ S) (h2 : φ ∈ S) (σ : Weil h) : σ ∈ S := by sorry
