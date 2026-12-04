-- Prove2me | Theorems.hex_87.hex_ad.Thm_P2M_PositivityTheory_ThKEnd_Cusp_LocB_what__f6c6b1a37eec
-- name    : P2M_PositivityTheory_ThKEnd_Cusp_LocB_what__f6c6b1a37eec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:41:47.539573+00:00
-- url     : https://prove2.me/theorems/87ad607c-d221-5cf3-a496-8281d5135ee4
-- title:
--   P2 M Positivity Theory Th KEnd Cusp Loc B what  f6c6b1a37eec: P2 M Positivity Theory Th KEnd Cusp Loc B what  f6c6b1a37eec
-- statement:
--   The P2 M Positivity Theory Th KEnd Cusp Loc B what  f6c6b1a37eec construction uses the P2 M Positivity Theory Th KEnd Cusp Loc B what  f6c6b1a37eec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ColOpSingle.lean#L20-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ColOpSingle.lean#L20-L53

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

theorem P2M_PositivityTheory_ThKEnd_Cusp_LocB_what__f6c6b1a37eec (h : IsUnif ϖ) (hl : LeftLaw ξ l) (a : Fin n) (i : Fin d) (p : ℤ) (β γ : Fin d → ℤ) (hb : ∀ y, γ y ≤ β y)
    (T : Finset (Fin n)) (hT : a ∉ T) :
    val ϖ l a i p T β γ = (GlobalTheory.SplitWeil.resCard k : ℂ) ^ T.card * val ϖ l a i p ∅ β γ := by sorry

alias «PositivityTheory».«ThKEnd».«Cusp».«LocB».«what₂» := P2M_PositivityTheory_ThKEnd_Cusp_LocB_what__f6c6b1a37eec
