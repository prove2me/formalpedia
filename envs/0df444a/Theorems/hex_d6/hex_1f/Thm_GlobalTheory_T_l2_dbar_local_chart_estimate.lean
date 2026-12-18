-- Prove2me | Theorems.hex_d6.hex_1f.Thm_GlobalTheory_T_l2_dbar_local_chart_estimate
-- name    : GlobalTheory.T.l2_dbar_local_chart_estimate
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:22:50.087835+00:00
-- url     : https://prove2.me/theorems/d61fcf6b-b633-5494-9278-5b407f1352a4
-- title:
--   T: l2 dbar local chart estimate
-- statement:
--   The T construction uses the l2 dbar local chart estimate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/L2DbarLocalChartEstimateStatement.lean#L153-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/L2DbarLocalChartEstimateStatement.lean#L153-L230

import Mathlib
import Definitions.hex_bc.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WirtConst
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_0f.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHolAdapted
import Definitions.hex_95.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeLocalConjOfNotGoodStatement
import Definitions.hex_48.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeLocalOfGoodEmbeddingStatement
import Definitions.hex_e7.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearEquivLift
import Definitions.hex_b0.hex_33.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsHolomorphicAdaptedChart
import Definitions.hex_ea.hex_d6.Def_Development_AutomorphicArithmetic_DivisorFrames_LogRatioMetricsAdapted
import Definitions.hex_03.hex_d6.Def_Development_AutomorphicArithmetic_DivisorFrames_LocalMetricLowerBound
import Definitions.hex_c6.hex_85.Def_Development_AutomorphicArithmetic_DivisorFrames_ChartMetricLowerBound
import Definitions.hex_c3.hex_72.Def_Development_AutomorphicArithmetic_DivisorFrames_CurvatureConnectionBound
import Definitions.hex_2b.hex_94.Def_Development_AutomorphicArithmetic_DivisorFrames_HolomorphicBallInnerRegion
import Definitions.hex_b5.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_L2DbarLocalChartEstimateStatement
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
open CategoryTheory AlgebraicGeometry GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo
open GlobalTheory.MatDeriv GlobalTheory.GradedNorm Matrix
open scoped ComplexOrder
open GlobalTheory.Toroidal

theorem GlobalTheory.T.l2_dbar_local_chart_estimate : Hypotheses2 → HypothesesH → OnCore fun D O x P => ∀ (c : O.s.Comp) (σ : D.what₂.LL →+* ℂ) (y₀ : GlobalTheory.CxPts (O.var c).str σ), y₀ ∉ offBd O.Φ c σ →
  ∃ (ch : GlobalTheory.AlgChart (O.var c).str σ (O.var c).dim) (U : Set (GlobalTheory.CxPts (O.var c).str σ))
    (Hh H0 : ∀ τ : D.host.E →+* ℂ, ReciprocityTheory.L2DbarEstimates.V (O.var c).dim → Matrix (Fin (O.S.Dw.mult τ)) (Fin (O.S.Dw.mult τ)) ℂ)
    (μ K c₀ C₀ : ℝ), IsOpen U ∧ y₀ ∈ U ∧ U ⊆ ch.e.source ∧ IsOpen (U ∩ offBd O.Φ c σ) ∧ 0 < c₀ ∧ 0 ≤ μ ∧
    ∀ y ∈ U, y ∈ offBd O.Φ c σ →
      (∀ n : Letter O.S.Dw → ℤ, lnRatio (metsOf x O.Φ c none σ n) (refMet x O.Φ c σ n) y =
        (∑ z : Letter O.S.Dw, (n z : ℝ) * (Real.log (grSq (Hh z.1 (ch.e y)) z.2) - Real.log (grSq (H0 z.1 (ch.e y)) z.2))) / 2) ∧
      ∀ τ : D.host.E →+* ℂ, (Hh τ (ch.e y)).PosDef ∧ (H0 τ (ch.e y)).PosDef ∧
        (∀ a b, DifferentiableAt ℝ (fun w => Hh τ w a b) (ch.e y) ∧ DifferentiableAt ℝ (fun w => H0 τ w a b) (ch.e y)) ∧
        (∀ v : Fin (O.S.Dw.mult τ) → ℂ, c₀ * ‖v‖ ^ 2 ≤ (star v ⬝ᵥ H0 τ (ch.e y) *ᵥ v).re ∧
          (star v ⬝ᵥ H0 τ (ch.e y) *ᵥ v).re ≤ C₀ * ‖v‖ ^ 2 ∧
          O.met.r c σ y ^ (-μ) * (star v ⬝ᵥ H0 τ (ch.e y) *ᵥ v).re ≤ (star v ⬝ᵥ Hh τ (ch.e y) *ᵥ v).re ∧
          (star v ⬝ᵥ Hh τ (ch.e y) *ᵥ v).re ≤ O.met.r c σ y ^ μ * (star v ⬝ᵥ H0 τ (ch.e y) *ᵥ v).re) ∧
        ∀ ξ : ReciprocityTheory.L2DbarEstimates.V (O.var c).dim, c₀ * ‖ξ‖ ≤ √(P.om c σ ch y ξ.ofLp) ∧ ∀ v : Fin (O.S.Dw.mult τ) → ℂ,
          ‖((H0 τ (ch.e y))⁻¹ * wirt (H0 τ) (ch.e y) ξ) *ᵥ v‖ ≤ C₀ * ‖ξ‖ * ‖v‖ ∧
          ‖((Hh τ (ch.e y))⁻¹ * wirt (Hh τ) (ch.e y) ξ - (H0 τ (ch.e y))⁻¹ * wirt (H0 τ) (ch.e y) ξ) *ᵥ v‖ ≤
            K * O.met.r c σ y ^ μ * Real.exp (O.met.r c σ y / 2) * √(P.om c σ ch y ξ.ofLp) * ‖v‖ := by sorry
