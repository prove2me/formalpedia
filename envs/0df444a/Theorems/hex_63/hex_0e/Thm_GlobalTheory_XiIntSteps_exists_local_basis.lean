-- Prove2me | Theorems.hex_63.hex_0e.Thm_GlobalTheory_XiIntSteps_exists_local_basis
-- name    : GlobalTheory.XiIntSteps.exists_local_basis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:56:09.504494+00:00
-- url     : https://prove2.me/theorems/630e93d4-0fb7-566c-8fa2-bb391b0d17ac
-- title:
--   Xi Int Steps: exists local basis
-- statement:
--   The Xi Int Steps construction uses the exists local basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntFormDescentBelow.lean#L26-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntFormDescentBelow.lean#L26-L93

import Mathlib
import Definitions.hex_b4.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoefMove
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_d3.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HolomorphicSectionsSpanRestrictionStatement
import Definitions.hex_91.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelativeDifferentOrderBoundedAbsoluteRamificatioStatement
import Definitions.hex_94.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceCombinationCoverFormIntegralOverPrimeStatement
import Definitions.hex_19.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuationMulLeOneOfTraceApproxIdempotentIntegralStatement
import Definitions.hex_65.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatCastPowMulValuationLeOneOfNotPowSuccDvdDifferStatement
import Definitions.hex_f5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemCuspFormsAllEmbeddingsOfInclusionReadingStatement
import Definitions.hex_57.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisBoundedModuleValuationRingPiStatement
import Definitions.hex_10.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalSectionBoundedNonzeroMultipleStatement
import Definitions.hex_e5.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupSetFinitelyGenerated
import Definitions.hex_1f.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralValuesAlgebraicPointsIffValueNonneg
import Definitions.hex_56.hex_86.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BddGoodOfBddAll
import Definitions.hex_a9.hex_ff.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SpanSteps
import Definitions.hex_e7.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntFormDescentBelow
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.NX Formalism.IndefR.FWT Formalism.IndefR.Lev GlobalTheory.CoverRead GlobalTheory.TowerCov GlobalTheory.Member
open scoped TensorProduct Matrix
open Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.XiIntSteps

theorem GlobalTheory.XiIntSteps.exists_local_basis {F : Type} [Field F] [NumberField F] (p : HeightOneSpectrum (𝓞 F)) {V : Type} [AddCommGroup V]
    [Module F V] (C : Submodule F V) [FiniteDimensional F C] (Int : V → Prop) (h0 : Int 0)
    (hadd : ∀ f g, Int f → Int g → Int (f + g)) (hsmul : ∀ (a : F) f, p.valuation F a ≤ 1 → Int f → Int (a • f))
    (hbd : ∀ f ∈ C, ∃ κ : F, κ ≠ 0 ∧ Int (κ • f)) {M : ℕ} (g : Fin M → V) (hg : ∀ i, g i ∈ C)
    (hgen : ∀ f ∈ C, Int f → ∃ o : Fin M → F, (∀ i, p.valuation F (o i) ≤ 1) ∧ f = ∑ i, o i • g i) :
    ∃ (m : ℕ) (β : Fin m → V), (∀ k, β k ∈ C ∧ Int (β k)) ∧ (∀ f ∈ C, ∃ c : Fin m → F, f = ∑ k, c k • β k) ∧
      ∀ c : Fin m → F, Int (∑ k, c k • β k) → ∀ k, p.valuation F (c k) ≤ 1 := by sorry
