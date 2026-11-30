-- Prove2me | Theorems.hex_bd.hex_70.Thm_PositivityTheory_ThKEnd_Two_Lat_pair
-- name    : PositivityTheory.ThKEnd.Two.Lat.pair
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:22:34.953981+00:00
-- url     : https://prove2.me/theorems/bd7050ab-de5d-58c4-8690-5250f91714b2
-- title:
--   Lat: pair
-- statement:
--   The Lat construction uses the pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/RightOfFd.lean#L61-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/RightOfFd.lean#L61-L72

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

theorem PositivityTheory.ThKEnd.Two.Lat.pair (L : Lat Γ) : ∃ (μ : Measure G) (𝓕 : Set G), μ.IsHaarMeasure ∧ MeasurableSet 𝓕 ∧
    (∀ x, ∃! γ : Γ, γ • x ∈ 𝓕) ∧ μ 𝓕 = 1 := by sorry
