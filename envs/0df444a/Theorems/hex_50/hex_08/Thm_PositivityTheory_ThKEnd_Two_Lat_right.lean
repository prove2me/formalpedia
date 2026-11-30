-- Prove2me | Theorems.hex_50.hex_08.Thm_PositivityTheory_ThKEnd_Two_Lat_right
-- name    : PositivityTheory.ThKEnd.Two.Lat.right
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:33:44.449772+00:00
-- url     : https://prove2.me/theorems/50080eba-29dc-43f4-a340-9faba6799985
-- title:
--   Lat: right
-- statement:
--   The Lat construction uses the right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/RightOfFd.lean#L53-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/RightOfFd.lean#L53-L59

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

theorem PositivityTheory.ThKEnd.Two.Lat.right (L : Lat Γ) (μ : Measure G) [μ.IsHaarMeasure] : μ.IsMulRightInvariant := by sorry
