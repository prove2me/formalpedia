-- Prove2me | Theorems.hex_87.hex_4c.Thm_UpperTheory_chart_metric_lower_bound
-- name    : UpperTheory.chart_metric_lower_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:24:20.846053+00:00
-- url     : https://prove2.me/theorems/874c2b68-d9d5-5980-a6ec-7531ef618ae5
-- title:
--   Upper Theory: chart metric lower bound
-- statement:
--   The Upper Theory construction uses the chart metric lower bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ChartMetricLowerBound.lean#L21-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ChartMetricLowerBound.lean#L21-L32

import Mathlib
import Definitions.hex_0f.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHolAdapted
import Definitions.hex_64.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentialControlUniformDelta
import Definitions.hex_c6.hex_85.Def_Development_AutomorphicArithmetic_DivisorFrames_ChartMetricLowerBound
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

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
open GlobalTheory.ShFam.Hor GlobalTheory.HermFrame GlobalTheory.Toroidal

theorem UpperTheory.chart_metric_lower_bound :
    OnCore fun D O x P => ∀ (c : O.s.Comp) (σ : D.what₂.LL →+* ℂ) (ch : GlobalTheory.AlgChart (O.var c).str σ (O.var c).dim) (y₀ : GlobalTheory.CxPts (O.var c).str σ), y₀ ∈ ch.e.source →
      ∃ (V : Set (GlobalTheory.CxPts (O.var c).str σ)) (c₀ : ℝ), IsOpen V ∧ y₀ ∈ V ∧ V ⊆ ch.e.source ∧ 0 < c₀ ∧
        ∀ y ∈ V, ∀ ξ : ReciprocityTheory.L2DbarEstimates.V (O.var c).dim, c₀ * ‖ξ‖ ≤ √(P.om c σ ch y ξ.ofLp) := by sorry
