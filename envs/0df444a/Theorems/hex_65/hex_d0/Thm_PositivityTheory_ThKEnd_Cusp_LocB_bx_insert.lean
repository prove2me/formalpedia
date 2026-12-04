-- Prove2me | Theorems.hex_65.hex_d0.Thm_PositivityTheory_ThKEnd_Cusp_LocB_bx_insert
-- name    : PositivityTheory.ThKEnd.Cusp.LocB.bx_insert
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:06:14.718632+00:00
-- url     : https://prove2.me/theorems/65d014c4-4ff5-551a-832e-1dc3dd6c5ec0
-- title:
--   Loc B: bx insert
-- statement:
--   The Loc B construction uses the bx insert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ColOpSingle.lean#L197-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ColOpSingle.lean#L197-L206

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

theorem PositivityTheory.ThKEnd.Cusp.LocB.bx_insert (h : IsUnif ϖ) (hl : LeftLaw ξ l) (a : Fin n) (T : Finset (Fin n)) (ha : a ∉ T) (p μ : ℤ) :
    bx ϖ l i₀ i₁ (insert a T) p μ = bx ϖ l i₀ i₁ T p μ +
      (GlobalTheory.SplitWeil.resCard k : ℂ) ^ T.card * val ϖ l a i₀ p ∅ (bs i₁ μ) (bs i₁ μ) := by sorry
