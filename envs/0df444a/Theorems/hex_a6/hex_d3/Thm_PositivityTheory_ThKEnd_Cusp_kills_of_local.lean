-- Prove2me | Theorems.hex_a6.hex_d3.Thm_PositivityTheory_ThKEnd_Cusp_kills_of_local
-- name    : PositivityTheory.ThKEnd.Cusp.kills_of_local
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:01:57.430637+00:00
-- url     : https://prove2.me/theorems/a6d3e216-06ac-5d77-9027-7f7b654468d3
-- title:
--   Cusp: kills of local
-- statement:
--   The Cusp construction uses the kills of local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ZariskiLocallyAffineLine.lean#L134-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ZariskiLocallyAffineLine.lean#L134-L140

import Definitions.hex_cd.hex_7a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_KeyThree
import Definitions.hex_f0.hex_b5.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ZariskiLocallyAffineLine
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
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp
open Filter Topology GlobalTheory.WeilM
variable {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
variable {k : Type} [Field k] [TopologicalSpace k] [Module k V] [ContinuousSMul k V]
variable [NeBot (𝓝[≠] (0 : k))]

theorem PositivityTheory.ThKEnd.Cusp.kills_of_local (k : Type) [Field k] [TopologicalSpace k] [Module k V] [ContinuousSMul k V] [NeBot (𝓝[≠] (0 : k))] {Λ : AddSubgroup V} (ho : IsOpen (Λ : Set V)) (hc : IsCompact (Λ : Set V)) (l : (V → ℂ) →ₗ[ℂ] ℂ) {U : Set V}
    (h : ∀ Y₀ ∈ U, ∃ Ω ∈ 𝓝 Y₀, Kills l Ω) : Kills l U := by sorry
