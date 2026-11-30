-- Prove2me | Theorems.hex_4b.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_SncProd_main
-- name    : GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.SncProd.main
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:22:59.43318+00:00
-- url     : https://prove2.me/theorems/4bfe8f2c-3d2d-539e-b50e-42b7489761ee
-- title:
--   Snc Prod: main
-- statement:
--   The Snc Prod construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TwistedChartContinuousProjection.lean#L87-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/TwistedChartContinuousProjection.lean#L87-L157

import Mathlib
import Definitions.hex_6b.hex_af.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsLocSec
import Definitions.hex_4e.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJMap
import Definitions.hex_5e.hex_76.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompatibleChartProductProjectionTwistedStatement
import Definitions.hex_2b.hex_50.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistedChartContinuousProjection
import Theorems.hex_5f.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_pullback
import Theorems.hex_99.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_TorusAct_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.SncProd

theorem GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.SncProd.main : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (n e : ℕ) (BM : BaseMetric M n) (τ : Ψ) (a : Fin N) (k₀ : K) (ca cb : Fin N) (RW : AnLogRes (mCoordIdeal (M.wCo (τ, a) k₀ ca cb RatFunc.X)) ⊤ e) (pr : RW.X → BM.Rb.X) (hc : Continuous pr) (ψ : RW.X → OpenPartialHomeomorph RW.X (Fin e → ℂ)) (kb : RW.X → Fin BM.Rb.A.n) (σ : RW.X → Fin n ↪ Fin e) (i₀ : RW.X → Fin e) (V : RW.X → Set RW.X) (u : RW.X → RW.X → ℂ) (hL : ∀ x, IsLocSec M BM.Rb τ a k₀ ca cb RW pr x (ψ x) (kb x) (σ x) (i₀ x) (V x) (u x)), HoloMap RW.A BM.Rb.A pr → ∀ c : ℝ, IsSNC RW.A (BM.L.pullback pr hc + secPot RW (potA M τ a k₀) V (fun x => (hL x).2.1) (fun x => (hL x).2.2.1) c) (fun x y => BM.s (pr x) (pr y) * diagSec ψ i₀ u x y) (Fin.snoc BM.m 1) (Fin.snoc (fun k => pr ⁻¹' BM.W k) (diagSet k₀ RW)) := by sorry
