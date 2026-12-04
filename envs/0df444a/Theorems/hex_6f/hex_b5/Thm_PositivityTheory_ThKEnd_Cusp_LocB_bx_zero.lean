-- Prove2me | Theorems.hex_6f.hex_b5.Thm_PositivityTheory_ThKEnd_Cusp_LocB_bx_zero
-- name    : PositivityTheory.ThKEnd.Cusp.LocB.bx_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:05:22.476484+00:00
-- url     : https://prove2.me/theorems/6fb55707-74ea-5c13-a1af-16c9732ced5b
-- title:
--   Loc B: bx zero
-- statement:
--   The Loc B construction uses the bx zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ColOpSingle.lean#L221-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ColOpSingle.lean#L221-L242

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

theorem PositivityTheory.ThKEnd.Cusp.LocB.bx_zero (h : IsUnif ϖ) (hi : i₀ ≠ i₁) (hψ : ∃ x, Le ϖ (c - 1) x ∧ ψ x ≠ 1) (hl' : ColLaw ψ {i₀} i₀ i₁ l) (p μ : ℤ)
    (hc : μ - p < c) : bx ϖ l i₀ i₁ Finset.univ p μ = 0 := by sorry
