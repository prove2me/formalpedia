-- Prove2me | Theorems.hex_a8.hex_ec.Thm_GlobalTheory_XiIntSteps_intForm_descent_below
-- name    : GlobalTheory.XiIntSteps.intForm_descent_below
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:43:04.362054+00:00
-- url     : https://prove2.me/theorems/a8ecfd3e-f359-54f9-a8ab-709175ff70ed
-- title:
--   Xi Int Steps: int Form descent below
-- statement:
--   The Xi Int Steps construction uses the int Form descent below property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntFormDescentBelow.lean#L95-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntFormDescentBelow.lean#L95-L175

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
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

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

theorem GlobalTheory.XiIntSteps.intForm_descent_below (l e : ℕ) (hl : l.Prime) : ∃ c₀ : ℕ, ∀ (D : D7) (T : CoreJ D), LawsJ T → ∀ j, Formalism.L2.Pj.InR D j →
    ∀ w : WeightFamilies.Wt D j, w.LastPos → Dom (wtA w) w.n →
    holSub0 (T.U j T.σ₀).X (laU (T.U j T.σ₀) (wtA w) w.n) ≤ Submodule.span ℂ (rdU (T.U j T.σ₀) ''
      {f | f ∈ sec (T.Q.Xo j) T.Q.c (wtA w) w.n ∧ rdU (T.U j T.σ₀) f ∈ holSub0 (T.U j T.σ₀).X (laU (T.U j T.σ₀) (wtA w) w.n)}) →
    (∀ k ∈ T.Kf j T.σ₀, ∀ h, T.mu j T.σ₀ (h * k) = T.mu j T.σ₀ h) →
    ∀ C : Cover T j T.σ₀, C.IsUnif → C.IsPinned (wtA w) w.n →
    ∀ (la : HeightOneSpectrum (𝓞 C.d.c₂.F)) (p : HeightOneSpectrum (𝓞 T.Q.c.F)),
      la.asIdeal.comap (RingOfIntegers.mapRingHom C.inc) = p.asIdeal →
      ((l : ℕ) : 𝓞 C.d.c₂.F) ∈ la.asIdeal → ((l : ℕ) : 𝓞 C.d.c₂.F) ∉ la.asIdeal ^ (e + 1) →
      ∀ φ ∈ C.intForms (wtA w) w.n {la}, (∀ k ∈ T.Kf j T.σ₀, ∀ h, φ (h * k) = φ h) →
        ∃ (m : ℕ) (x : Fin m → C.d.c₂.F) (ψ : Fin m → (GA D (T.V j T.σ₀) → ℂ)), (∀ i, la.valuation C.d.c₂.F (x i) ≤ 1) ∧
          (∀ i, ψ i ∈ baseInt T j T.σ₀ (wtA w) w.n {p}) ∧ ((l : ℂ) ^ c₀) • φ = ∑ i, C.σ₂ (x i) • ψ i := by sorry
