-- Prove2me | Theorems.hex_aa.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_C2ConvergencePullback_local_c2_convergence_pullback_11f147294fe5
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_C2ConvergencePullback_local_c2_convergence_pullback_11f147294fe5
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:34:36.899142+00:00
-- url     : https://prove2.me/theorems/aa3c3164-6ae0-5d6a-bc93-60bc2fd2a5b8
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit C2 Convergence Pullback local c2 convergence pullback 11f147294fe5: P2 M Ground Theory Heights  Heights Analytic Limit C2 Convergence Pullback local
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit C2 Convergence Pullback local c2 convergence pullback 11f147294fe5 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit C2 Convergence Pullback local c2 convergence pullback 11f147294fe5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/TendstoLocallyUniformlyOnOfNhds.lean#L84-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/TendstoLocallyUniformlyOnOfNhds.lean#L84-L136

import Mathlib
import Definitions.hex_1f.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StatementsPullback
import Definitions.hex_d5.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_TendstoLocallyUniformlyOnOfNhds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Filter Topology Set ContinuousLinearMap
open scoped ContDiff
open ReciprocityTheory.AnForm.M (FinHolAtlas HoloMap)
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.C2ConvergencePullback
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_C2ConvergencePullback_local_c2_convergence_pullback_11f147294fe5 {ι : Type*} {p : Filter ι} {W : Set X} (hW : IsOpen W) {τ : X → Y}
    (hτ : ∀ y ∈ W, ContDiffAt ℝ 2 τ y) {U : Set Y} (hWU : MapsTo τ W U)
    {G : ι → Y → ℝ} {Φ : Y → ℝ} (hG : ∀ᶠ t in p, ∀ z ∈ U, ContDiffAt ℝ 2 (G t) z)
    (hΦ : ∀ z ∈ U, ContDiffAt ℝ 2 Φ z) {F : ι → X → ℝ} {Ψ : X → ℝ}
    (hF : ∀ t, ∀ y ∈ W, F t y = G t (τ y)) (hΨ : ∀ y ∈ W, Ψ y = Φ (τ y))
    {K : Set X} (hK : IsCompact K) (hKW : K ⊆ W)
    (h0 : TendstoUniformlyOn G Φ p (τ '' K))
    (h1 : TendstoUniformlyOn (fun t => fderiv ℝ (G t)) (fderiv ℝ Φ) p (τ '' K))
    (h2 : TendstoUniformlyOn (fun t => fderiv ℝ (fderiv ℝ (G t))) (fderiv ℝ (fderiv ℝ Φ)) p
      (τ '' K)) :
    TendstoUniformlyOn F Ψ p K ∧ TendstoUniformlyOn (fun t => fderiv ℝ (F t)) (fderiv ℝ Ψ) p K ∧
      TendstoUniformlyOn (fun t => fderiv ℝ (fderiv ℝ (F t))) (fderiv ℝ (fderiv ℝ Ψ)) p K := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«C2ConvergencePullback».«local_c2_convergence_pullback» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_C2ConvergencePullback_local_c2_convergence_pullback_11f147294fe5
