-- Prove2me | Theorems.hex_56.hex_4a.Thm_GlobalTheory_KernelBd_cov_bound
-- name    : GlobalTheory.KernelBd.cov_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:37:52.192909+00:00
-- url     : https://prove2.me/theorems/564a2a68-2c52-536d-b330-99c527cc24e1
-- title:
--   Kernel Bd: cov bound
-- statement:
--   The Kernel Bd construction uses the cov bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelStatement.lean#L69-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelStatement.lean#L69-L95

import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_13.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegrableMonomialMulConjComplexGaussian
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformDerivativeApproxStatement
import Definitions.hex_66.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KaehlerFormCompactBoundsStatement
import Definitions.hex_e2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelStatement
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory MeasureTheory Set Metric
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.L2DbarEstimates GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ChernReg
open GlobalTheory GlobalTheory.KernelBd
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem GlobalTheory.KernelBd.cov_bound [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {s : Set E} (hs : MeasurableSet s) {Φ : E → E} {Φ' : E → E →L[ℝ] E}
    (hΦ : ∀ x ∈ s, HasFDerivWithinAt Φ (Φ' x) s x) (hinj : InjOn Φ s) {δ : ℝ} (hδ : 0 < δ)
    (hdet : ∀ x ∈ s, δ ≤ |(Φ' x).det|) {g : E → ℝ} (hg : IntegrableOn g (Φ '' s) μ) :
    IntegrableOn (g ∘ Φ) s μ ∧ ∫ x in s, |g (Φ x)| ∂μ ≤ δ⁻¹ * ∫ x in Φ '' s, |g x| ∂μ := by sorry
