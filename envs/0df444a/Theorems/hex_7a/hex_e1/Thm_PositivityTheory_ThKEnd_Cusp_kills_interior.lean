-- Prove2me | Theorems.hex_7a.hex_e1.Thm_PositivityTheory_ThKEnd_Cusp_kills_interior
-- name    : PositivityTheory.ThKEnd.Cusp.kills_interior
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:05:39.626507+00:00
-- url     : https://prove2.me/theorems/7ae10126-abbf-596d-9fcf-193aa859bb5d
-- title:
--   Cusp: kills interior
-- statement:
--   The Cusp construction uses the kills interior property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ZariskiLocallyAffineLine.lean#L142-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ZariskiLocallyAffineLine.lean#L142-L165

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

theorem PositivityTheory.ThKEnd.Cusp.kills_interior {Λ : AddSubgroup V} (ho : IsOpen (Λ : Set V)) (hc : IsCompact (Λ : Set V)) (l : (V → ℂ) →ₗ[ℂ] ℂ) {U Ω : Set V}
    (hU : Kills l U) (h : ∀ Y ∈ Ω, Y ∈ U ∨ ∃ (s : V →ₗ[k] V) (c : ℂ), c ≠ 1 ∧ s Y = Y ∧ (∀ v, s v ∈ Λ ↔ v ∈ Λ) ∧
      ∀ φ ∈ SB V, l (fun y => φ (s y)) = c * l φ) : Kills l (interior Ω) := by sorry
