-- Prove2me | Theorems.hex_8c.hex_c3.Thm_PositivityTheory_ThKEnd_Two_Lat_isAv_uniq
-- name    : PositivityTheory.ThKEnd.Two.Lat.isAv_uniq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:25:30.639133+00:00
-- url     : https://prove2.me/theorems/8cc36cac-0f4b-5bbe-9496-d4d401fb74d3
-- title:
--   Lat: is Av uniq
-- statement:
--   The Lat construction uses the is Av uniq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/RightOfFd.lean#L95-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/RightOfFd.lean#L95-L99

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
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {Γ : Subgroup G}
variable [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
variable {H : Type} [Group H] {ι : G →* H} {f c c' : H → ℂ}

theorem PositivityTheory.ThKEnd.Two.Lat.isAv_uniq (L : Lat Γ) {ι : G → H} (h : IsAv Γ ι f c) (h' : IsAv Γ ι f c') : c = c' := by sorry
