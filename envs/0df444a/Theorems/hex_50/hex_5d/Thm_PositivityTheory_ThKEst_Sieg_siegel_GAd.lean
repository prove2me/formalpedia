-- Prove2me | Theorems.hex_50.hex_5d.Thm_PositivityTheory_ThKEst_Sieg_siegel_GAd
-- name    : PositivityTheory.ThKEst.Sieg.siegel_GAd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:03:29.149639+00:00
-- url     : https://prove2.me/theorems/505db09b-0ce7-5254-b30b-15fa2773eaf9
-- title:
--   Sieg: siegel GAd
-- statement:
--   The Sieg construction uses the siegel GAd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/SiegelAll.lean#L46-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/SiegelAll.lean#L46-L129

import Definitions.hex_53.hex_85.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LintegralLeOfCover
import Definitions.hex_9c.hex_63.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LeHeightOfIsTorusElt
import Definitions.hex_28.hex_3e.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SiegelAll
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst PositivityTheory.ThKEst.Sieg
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.SiegelSet GlobalTheory.Orb Matrix
open Formalism.UG (cT)
open scoped Pointwise
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n r : ℕ} {J : Matrix (Fin n) (Fin n) E} {X Y : Matrix (Fin n) (Fin r) E}

theorem PositivityTheory.ThKEst.Sieg.siegel_GAd (hS : GlobalTheory.Published.SiegelSetUnitary) (h : IsCMExt F E σ) (hJ : IsHermND σ J)
    (hW : IsWittFrame σ J X Y) {a : (Fin r → ℝ) → GAd σ J} (hadd : ∀ s t, a (s + t) = a s * a t) (hcont : Continuous a)
    (htor : ∀ t, IsTorusElt σ J X Y (fun i => Real.exp (t i)) (a t)) :
    (∃ Ω : Set (GAd σ J), IsCompact Ω ∧ ∀ g, ∃ γ ∈ ratPts σ J, ∃ t ∈ Cone r, ∃ κ ∈ Ω, γ * g = a t * κ) ∧
    (∀ (μ : Measure (GAd σ J)) (D : Set (GAd σ J)), μ.IsHaarMeasure → IsFundamentalDomain (ratPts σ J) D μ →
      ∃ (K : ℝ≥0∞) (Ω : Set (GAd σ J)), K < ⊤ ∧ IsCompact Ω ∧ ∀ φ : (Fin r → ℝ) → ℝ≥0∞, Measurable φ →
        ∀ f : GAd σ J → ℝ≥0∞, Measurable f → (∀ γ ∈ ratPts σ J, ∀ g, f (γ * g) = f g) →
          (∀ t ∈ Cone r, ∀ κ ∈ Ω, f (a t * κ) ≤ φ t) →
          ∫⁻ g in D, f g ∂μ ≤ K * ∫⁻ t in Cone r, φ t * ENNReal.ofReal (Real.exp (-(Module.finrank ℚ E * rho2 n t)))) ∧
    ∃ (C : ℝ) (k : ℕ), ∀ t ∈ Cone r, (height σ J (a t) : ℝ) ≤ C * Real.exp (k * ∑ i, t i) ∧
      ∀ γ ∈ ratPts σ J, Real.exp (∑ i, t i) ≤ C * (height σ J (γ * a t) : ℝ) ^ k := by sorry
