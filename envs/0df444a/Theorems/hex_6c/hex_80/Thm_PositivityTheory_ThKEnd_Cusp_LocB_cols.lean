-- Prove2me | Theorems.hex_6c.hex_80.Thm_PositivityTheory_ThKEnd_Cusp_LocB_cols
-- name    : PositivityTheory.ThKEnd.Cusp.LocB.cols
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:41:15.13091+00:00
-- url     : https://prove2.me/theorems/6c801816-6f36-57a4-a223-1508259ef57a
-- title:
--   Loc B: cols
-- statement:
--   The Loc B construction uses the cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ColOpSingle.lean#L60-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ColOpSingle.lean#L60-L91

import Definitions.hex_31.hex_61.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_LeSuccIff
import Definitions.hex_91.hex_64.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ColOpSingle
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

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

theorem PositivityTheory.ThKEnd.Cusp.LocB.cols (h : IsUnif ϖ) (hψ : ∀ x, Le ϖ c x → ψ x = 1) (hl : ColLaw ψ {i₀} i₀ i₁ l) (a : Fin n) (p : ℤ) (β γ : Fin d → ℤ)
    (hb : ∀ y, γ y ≤ β y) (hc : c ≤ β i₁ - 1 - p) (U : Finset (Fin d)) (hU : i₀ ∉ U) :
    val ϖ l a i₀ p ∅ (fun y => β y - if y ∈ U then 1 else 0) γ =
      (GlobalTheory.SplitWeil.resCard k : ℂ) ^ U.card * val ϖ l a i₀ p ∅ β γ := by sorry
