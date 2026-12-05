-- Prove2me | Theorems.hex_c1.hex_c9.Thm_PositivityTheory_Rg_DzCount_B_TorusConjugationFixed_conj_torus_sub_apply
-- name    : PositivityTheory.Rg.DzCount.B.TorusConjugationFixed.conj_torus_sub_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T19:21:05.866478+00:00
-- url     : https://prove2.me/theorems/c1c90e81-d504-5e96-b5b8-2e641608c3dc
-- title:
--   Torus Conjugation Fixed: conj torus sub apply
-- statement:
--   The Torus Conjugation Fixed construction uses the conj torus sub apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GaloisPermutationReps/SubquotientEquivalence/ConjTorusSubApply.lean#L50-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GaloisPermutationReps/SubquotientEquivalence/ConjTorusSubApply.lean#L50-L56

import Mathlib
import Definitions.hex_13.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_IsTypeMap
import Definitions.hex_de.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ApplyMemTwKerOfNormalizer
import Definitions.hex_65.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsCommensuratedKO
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonJacquetOfPerm
import Definitions.hex_2e.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_ConjTorusSubApply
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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.DzCount PositivityTheory.Rg.DzCount.B
open PositivityTheory.Rg.DzCount.B.TorusConjugationFixed
open GlobalTheory.IwahoriInj GlobalTheory.DepthZeroJac
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem PositivityTheory.Rg.DzCount.B.TorusConjugationFixed.conj_torus_sub_apply (ϖ : kˣ) (a : Fin n → ℤ) (g : GL (Fin n) k) (i l : Fin n) :
    ((GlobalTheory.GLDoubling.torusElt k (Fin n) ϖ a * g * (GlobalTheory.GLDoubling.torusElt k (Fin n) ϖ a)⁻¹).val - 1) i l =
      (ϖ : k) ^ a i * (g.val - 1) i l * ((ϖ : k) ^ a l)⁻¹ := by sorry
