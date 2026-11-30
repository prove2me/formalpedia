-- Prove2me | Theorems.hex_c8.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_integral_symMeasure_19088cfb9a31
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_integral_symMeasure_19088cfb9a31
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:03:21.047025+00:00
-- url     : https://prove2.me/theorems/c85d0500-c36c-58a9-9bcb-cfafdc740273
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel An Res To Analytic Res integral sym Measure 19088cfb9a31: P2 M Ground Theory Heights  Heights Hilbert Samuel An Res To Analytic Res integral sym Meas
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel An Res To Analytic Res integral sym Measure 19088cfb9a31 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel An Res To Analytic Res integral sym Measure 19088cfb9a31 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAnResToAnalyticRes.lean#L420-L440
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PAnResToAnalyticRes.lean#L420-L440

import Mathlib
import Definitions.hex_99.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAnResToAnalyticRes
import Definitions.hex_a0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNonvanishingDense
import Definitions.hex_01.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_EvalEqZeroOfAevalEqZero
import Definitions.hex_06.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResChiSymMeasure
import Definitions.hex_ad.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_MemCoordIdealOfIsHomogeneous
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Definitions.hex_0d.hex_45.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeIntB
import Definitions.hex_c2.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PAnResToAnalyticRes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Filter Topology
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.AnResToAnalyticRes
set_option linter.unusedSectionVars false
variable {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_integral_symMeasure_19088cfb9a31 {M : Type} [MeasurableSpace M] (dV : Measure M) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {G : (Ix κ → ℂ) → E} (hG : StronglyMeasurable G) {f : M → Ix κ → ℂ}
    (hf : Measurable f)
    (hi : Integrable (fun y => G (f y)) dV ↔ Integrable (fun y => G (conjPt (f y))) dV) :
    ∫ z, G z ∂IndefiniteRowSideFullHecke.HilbertSamuel.symMeasure f dV =
      (2⁻¹ : ℝ) • ((∫ y, G (f y) ∂dV) + ∫ y, G (conjPt (f y)) ∂dV) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AnResToAnalyticRes».«integral_symMeasure» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_integral_symMeasure_19088cfb9a31
