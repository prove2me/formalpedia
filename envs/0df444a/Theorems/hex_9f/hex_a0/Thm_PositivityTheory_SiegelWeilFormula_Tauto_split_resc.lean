-- Prove2me | Theorems.hex_9f.hex_a0.Thm_PositivityTheory_SiegelWeilFormula_Tauto_split_resc
-- name    : PositivityTheory.SiegelWeilFormula.Tauto.split_resc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:15:36.638431+00:00
-- url     : https://prove2.me/theorems/9fa09373-f336-56dd-87b5-43329b3baa3d
-- title:
--   Tauto: split resc
-- statement:
--   The Tauto construction uses the split resc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaAutomorphy/ThetaSumRationalInvariant.lean#L58-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaAutomorphy/ThetaSumRationalInvariant.lean#L58-L73

import Definitions.hex_7d.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AuxiliaryPrimeFunction
import Definitions.hex_6c.hex_c6.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_WeilRepRationalDarbouxFixesThetaDistribution
import Definitions.hex_b2.hex_20.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EqZeroOfTheta
import Definitions.hex_c0.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumTensorProduct
import Definitions.hex_a6.hex_d2.Def_Development_WeilBound_ThetaLifts_LatticeBasics_RatEquiv
import Definitions.hex_90.hex_dd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_CompFinFinOne
import Definitions.hex_91.hex_48.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaAutomorphy_ThetaSumRationalInvariant
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Tauto
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
omit [NumberField F] [NumberField E]

theorem PositivityTheory.SiegelWeilFormula.Tauto.split_resc {R K : Type} [CommRing R] [CommRing K] [Algebra R K] [Invertible (2 : R)] {c : K →ₐ[R] K}
    {α β ν κ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ν] [DecidableEq ν] [Fintype κ]
    {ξ ξ' u v : K} (h : ξ = ξ' * u * v) (hv : IsUnit v) {JA JA' : Matrix α α K} {JB JB' : Matrix β β K}
    (hA : JA' = u • JA) (hB : JB' = v • JB) {C : TestClass R} {ψ : AddChar R ℂ} {d : Darboux (symp c ξ JA JB) κ}
    {χ : Kˣ →* Circle} {Cy : Matrix β ν K} {om : UG c JB →* Module.End ℂ ((κ → R) → ℂ)}
    (hS : IsSplitting C ψ d (actB c) om) (hR : SiegelRule c C ψ ξ JA JB d χ Cy om) :
    ∃ (d' : Darboux (symp c ξ' JA' JB') κ) (om' : UG c JB' →* Module.End ℂ ((κ → R) → ℂ)), d'.e = d.e ∧
      IsSplitting C ψ d' (actB c) om' ∧ SiegelRule c C ψ ξ' JA' JB' d' χ Cy om' ∧
      ∀ g : UG c JB, ∃ g' : UG c JB', g'.1 = g.1 ∧ om' g' = om g := by sorry
