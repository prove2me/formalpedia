-- Prove2me | Theorems.hex_92.hex_6c.Thm_UpperTheory_local_metric_lower_bound
-- name    : UpperTheory.local_metric_lower_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:26:59.845247+00:00
-- url     : https://prove2.me/theorems/926cca90-663f-5222-ab43-fa36515534c9
-- title:
--   Upper Theory: local metric lower bound
-- statement:
--   The Upper Theory construction uses the local metric lower bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LocalMetricLowerBound.lean#L66-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LocalMetricLowerBound.lean#L66-L97

import Mathlib
import Definitions.hex_0f.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHolAdapted
import Definitions.hex_c3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PosDefUniformBoundsNearPointStatement
import Definitions.hex_03.hex_d6.Def_Development_AutomorphicArithmetic_DivisorFrames_LocalMetricLowerBound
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
open GlobalTheory.ShFam.Hor GlobalTheory.HermFrame GlobalTheory.Toroidal

theorem UpperTheory.local_metric_lower_bound :
    OnCore fun D O x P => ∀ (c : O.s.Comp) (σ : D.what₂.LL →+* ℂ) (ch : GlobalTheory.AlgChart (O.var c).str σ (O.var c).dim) (U : Set (GlobalTheory.CxPts (O.var c).str σ)) (g : ∀ p : GlobalTheory.CxPts (O.var c).str σ, (O.Φ.C c).FrameAt p), GlobalTheory.BdGram.IsHolAdapted O ch U g →
      ∀ y₀ ∈ U, ∃ (V : Set (GlobalTheory.CxPts (O.var c).str σ)) (c₀ C₀ : ℝ), IsOpen V ∧ y₀ ∈ V ∧ V ⊆ U ∧ 0 < c₀ ∧
        ∀ y ∈ V, ∀ τ : D.host.E →+* ℂ, (∀ a b, DifferentiableAt ℝ (fun w => GlobalTheory.BdGram.gramIn O (x.eigMet (embOf O.κ.e σ)) ch g τ w a b) (ch.e y)) ∧
          ∀ v : Fin (O.S.Dw.mult τ) → ℂ, c₀ * ‖v‖ ^ 2 ≤ (star v ⬝ᵥ GlobalTheory.BdGram.gramIn O (x.eigMet (embOf O.κ.e σ)) ch g τ (ch.e y) *ᵥ v).re ∧
            (star v ⬝ᵥ GlobalTheory.BdGram.gramIn O (x.eigMet (embOf O.κ.e σ)) ch g τ (ch.e y) *ᵥ v).re ≤ C₀ * ‖v‖ ^ 2 ∧
            ∀ ξ : ReciprocityTheory.L2DbarEstimates.V (O.var c).dim, ‖((GlobalTheory.BdGram.gramIn O (x.eigMet (embOf O.κ.e σ)) ch g τ (ch.e y))⁻¹ * wirt (GlobalTheory.BdGram.gramIn O (x.eigMet (embOf O.κ.e σ)) ch g τ) (ch.e y) ξ) *ᵥ v‖ ≤ C₀ * ‖ξ‖ * ‖v‖ := by sorry
