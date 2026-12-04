-- Prove2me | Theorems.hex_91.hex_44.Thm_PositivityTheory_ThKEnd_Cusp_LocB_stepB
-- name    : PositivityTheory.ThKEnd.Cusp.LocB.stepB
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:11:21.702942+00:00
-- url     : https://prove2.me/theorems/914450ce-0c2e-5c00-9158-4cf952f23234
-- title:
--   Loc B: step B
-- statement:
--   The Loc B construction uses the step B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ColOpSingle.lean#L179-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ColOpSingle.lean#L179-L192

import Definitions.hex_31.hex_61.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_LeSuccIff
import Definitions.hex_91.hex_64.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ColOpSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp PositivityTheory.ThKEnd.Cusp.LocB
open ValuativeRel GlobalTheory.WeilM GlobalTheory.SplitFlip
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ} {ϖ : kˣ}
  {ξ : kˣ →* ℂˣ} {ψ : AddChar k ℂ} {c : ℤ} {l : (Matrix (Fin n) (Fin d) k → ℂ) →ₗ[ℂ] ℂ} {i₀ i₁ : Fin d}

theorem PositivityTheory.ThKEnd.Cusp.LocB.stepB (h : IsUnif ϖ) (hi : i₀ ≠ i₁) (hψ : ∀ x, Le ϖ c x → ψ x = 1) (hl' : ColLaw ψ {i₀} i₀ i₁ l)
    (hs : ∀ φ ∈ SB (Matrix (Fin n) (Fin d) k),
      (∀ Y, ¬ LinearIndependent k ![fun a => Y a i₀, fun a => Y a i₁] → φ Y = 0) → l φ = 0) (a : Fin n)
    (p μ : ℤ) (hc : c ≤ μ - p) : val ϖ l a i₀ p ∅ (bs i₁ μ) (bs i₁ μ) =
      (GlobalTheory.SplitWeil.resCard k : ℂ) * val ϖ l a i₀ p ∅ (bs i₁ (μ + 1)) (bs i₁ (μ + 1)) := by sorry
