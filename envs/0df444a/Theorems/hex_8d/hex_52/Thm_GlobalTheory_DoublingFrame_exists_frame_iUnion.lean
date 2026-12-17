-- Prove2me | Theorems.hex_8d.hex_52.Thm_GlobalTheory_DoublingFrame_exists_frame_iUnion
-- name    : GlobalTheory.DoublingFrame.exists_frame_iUnion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:53:24.022946+00:00
-- url     : https://prove2.me/theorems/8d52753d-252f-593b-9cf2-deb470fd0d2d
-- title:
--   Doubling Frame: exists frame i Union
-- statement:
--   The Doubling Frame construction uses the exists frame i Union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualRiemannFramedCharts.lean#L110-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualRiemannFramedCharts.lean#L110-L184

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_c9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPeriodChartDualRiemannStatement
import Definitions.hex_e4.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicLogOnConvex
import Definitions.hex_6c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormFderivLeOfClosedBallSubset
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_f1.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualRiemannFramedCharts
import Theorems.hex_e1.hex_c4.Thm_ReciprocityTheory_L2DbarEstimates_I_cov
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat IsMetric cov IsFactor IsPeriodMap transl per)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.DoublingFrame

theorem GlobalTheory.DoublingFrame.exists_frame_iUnion {X J : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {Ω : Set X} (S : ℕ → Set X)
    (U : J → Set X) (c G : J → J → X → ℂ) (h : X → X) (f₀ : J → X → ℂ) (hS : ∀ n, IsOpen (S n))
    (hmono : Monotone S) (hΩ : Ω = ⋃ n, S n) (hU : ∀ i, IsOpen (Ω ∩ U i)) (hcov : ∀ P ∈ Ω, ∃ i, P ∈ U i)
    (hd : Differentiable ℂ h) (hm : ∀ n, MapsTo h (S (n + 1)) (S n)) (hm0 : MapsTo h (S 0) (S 0))
    (hc : ∀ i, ∀ P ∈ Ω ∩ U i, c i i P = 1)
    (hG : ∀ b a, DifferentiableOn ℂ (G b a) (Ω ∩ U b ∩ h ⁻¹' U a) ∧ ∀ Q ∈ Ω ∩ U b ∩ h ⁻¹' U a, G b a Q ≠ 0)
    (hGc : ∀ b a b' a', ∀ Q ∈ Ω, Q ∈ U b → Q ∈ U b' → h Q ∈ U a → h Q ∈ U a' →
      G b a Q * c a a' (h Q) ^ 4 = c b b' Q * G b' a' Q)
    (hf₀ : ∀ i, DifferentiableOn ℂ (f₀ i) (S 0 ∩ U i) ∧ ∀ P ∈ S 0 ∩ U i, f₀ i P ≠ 0 ∧
      (∀ j, P ∈ U j → f₀ i P = c i j P * f₀ j P) ∧ ∀ a, h P ∈ U a → f₀ i P = G i a P * f₀ a (h P) ^ 4) :
    ∃ f : J → X → ℂ, ∀ i, DifferentiableOn ℂ (f i) (Ω ∩ U i) ∧
      ∀ P ∈ Ω ∩ U i, f i P ≠ 0 ∧ ∀ j, P ∈ U j → f i P = c i j P * f j P := by sorry
