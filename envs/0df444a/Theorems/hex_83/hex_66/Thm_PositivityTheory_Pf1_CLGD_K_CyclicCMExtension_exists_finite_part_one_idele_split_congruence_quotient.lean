-- Prove2me | Theorems.hex_83.hex_66.Thm_PositivityTheory_Pf1_CLGD_K_CyclicCMExtension_exists_finite_part_one_idele_split_congruence_quotient
-- name    : PositivityTheory.Pf1.CLGD.K.CyclicCMExtension.exists_finite_part_one_idele_split_congruence_quotient
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T20:42:37.041147+00:00
-- url     : https://prove2.me/theorems/8366a073-0e7f-57b2-a0b6-e73f41cbbc36
-- title:
--   Cyclic CMExtension: exists finite part one idele split congruence quotient
-- statement:
--   The Cyclic CMExtension construction uses the exists finite part one idele split congruence quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/WeilGroupRestriction/CyclicCMExtension.lean#L721-L788
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/WeilGroupRestriction/CyclicCMExtension.lean#L721-L788

import Mathlib
import Definitions.hex_1a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOneStatement
import Definitions.hex_6e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilGroupAtPlaceDenseInDecompositionGroupStatement
import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_02.hex_e6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_CyclicCMExtension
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst GlobalTheory.UnitaryBC GlobalTheory.HeckeGal Neutral.B1 Formalism.L2.Host Formalism.MainNotions.N
open PositivityTheory.Pf1.CLGD.DescRes
open scoped Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K PositivityTheory.Pf1.CLGD.K.CyclicCMExtension
open ComplexConjugate

theorem PositivityTheory.Pf1.CLGD.K.CyclicCMExtension.exists_finite_part_one_idele_split_congruence_quotient {E Ω : Type} [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    (N : Subgroup (G E Ω)) (hN : N.Normal) (hNo : IsOpen (N : Set (G E Ω)))
    (S0 : Set (HeightOneSpectrum (𝓞 (maximalRealSubfield E)))) (hS0 : S0.Finite) :
    ∃ (T : Finset (HeightOneSpectrum (𝓞 (maximalRealSubfield E))))
      (B : HeightOneSpectrum (𝓞 (maximalRealSubfield E)) → ValuationSubring Ω),
      (∀ t ∈ T, t ∉ S0) ∧ (∀ t ∈ T, IsPlaceOver (B t) t) ∧
      ∀ g : G E Ω, ∃ t ∈ T, ∃ σ : G E Ω, σ * g⁻¹ ∈ N ∧ ∃ τ : G (maximalRealSubfield E) Ω,
        τ⁻¹ * res (maximalRealSubfield E) σ * τ ∈ Dec (F := maximalRealSubfield E) (B t) := by sorry
