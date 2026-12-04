-- Prove2me | Theorems.hex_ae.hex_f7.Thm_PositivityTheory_ThKEnd_Two_Semi_lat
-- name    : PositivityTheory.ThKEnd.Two.Semi.lat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:22:34.9745+00:00
-- url     : https://prove2.me/theorems/aef77f73-5714-5683-a629-5b9e682f29a9
-- title:
--   Semi: lat
-- statement:
--   The Semi construction uses the lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/RightOfFd.lean#L183-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/RightOfFd.lean#L183-L194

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

theorem PositivityTheory.ThKEnd.Two.Semi.lat [IsTopologicalGroup S] (h : Semi Γ ΓA ΓB j ι p π) (LA : Lat ΓA) (LB : Lat ΓB) (hc : Countable Γ)
    (hd : DiscreteTopology Γ) : Lat Γ := by sorry
