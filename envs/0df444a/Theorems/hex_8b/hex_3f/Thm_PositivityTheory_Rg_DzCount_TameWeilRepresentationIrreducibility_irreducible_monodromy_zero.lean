-- Prove2me | Theorems.hex_8b.hex_3f.Thm_PositivityTheory_Rg_DzCount_TameWeilRepresentationIrreducibility_irreducible_monodromy_zero
-- name    : PositivityTheory.Rg.DzCount.TameWeilRepresentationIrreducibility.irreducible_monodromy_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:12:08.012417+00:00
-- url     : https://prove2.me/theorems/8b3fdc9d-7b04-5ef2-9708-9f8374d8e99b
-- title:
--   Tame Weil Representation Irreducibility: irreducible monodromy zero
-- statement:
--   The Tame Weil Representation Irreducibility construction uses the irreducible monodromy zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GaloisPermutationReps/SubquotientEquivalence/MemOfTameGeneratorFrobenius.lean#L90-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GaloisPermutationReps/SubquotientEquivalence/MemOfTameGeneratorFrobenius.lean#L90-L111

import Mathlib
import Definitions.hex_13.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_IsTypeMap
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_65.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTameGenAt
import Definitions.hex_01.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationApplyOfWild
import Definitions.hex_0c.hex_29.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_MemOfTameGeneratorFrobenius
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
variable {V V' : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']

theorem PositivityTheory.Rg.DzCount.TameWeilRepresentationIrreducibility.irreducible_monodromy_zero (a : WDRep h V) (ha : a.ρ.IsIrreducible) : a.N = 0 := by sorry
