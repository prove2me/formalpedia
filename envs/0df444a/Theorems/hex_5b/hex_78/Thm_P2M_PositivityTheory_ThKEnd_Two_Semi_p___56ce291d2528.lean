-- Prove2me | Theorems.hex_5b.hex_78.Thm_P2M_PositivityTheory_ThKEnd_Two_Semi_p___56ce291d2528
-- name    : P2M_PositivityTheory_ThKEnd_Two_Semi_p___56ce291d2528
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:53:43.310657+00:00
-- url     : https://prove2.me/theorems/5b78a76d-b128-4f53-9d53-c4539176a1ac
-- title:
--   P2 M Positivity Theory Th KEnd Two Semi p   56ce291d2528: P2 M Positivity Theory Th KEnd Two Semi p   56ce291d2528
-- statement:
--   The P2 M Positivity Theory Th KEnd Two Semi p   56ce291d2528 construction uses the P2 M Positivity Theory Th KEnd Two Semi p   56ce291d2528 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/RightOfFd.lean#L178-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/RightOfFd.lean#L178-L181

import Mathlib
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_47.hex_92.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_RightOfFd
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
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Two
open MeasureTheory
open scoped Pointwise ENNReal
variable {S A B : Type} [Group S] [Group A] [Group B] [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace B]
  {Γ : Subgroup S} {ΓA : Subgroup A} {ΓB : Subgroup B} {j : A →* S} {ι : B →* S} {p : S → A} {π : S →* B}

theorem P2M_PositivityTheory_ThKEnd_Two_Semi_p___56ce291d2528 (h : Semi Γ ΓA ΓB j ι p π) (b : B) : p (ι b) = 1 := by sorry

alias «PositivityTheory».«ThKEnd».«Two».«Semi».«p_ι» := P2M_PositivityTheory_ThKEnd_Two_Semi_p___56ce291d2528
