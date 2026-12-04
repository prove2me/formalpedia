-- Prove2me | Theorems.hex_57.hex_f0.Thm_PositivityTheory_ThKEnd_Cusp_sb_comp
-- name    : PositivityTheory.ThKEnd.Cusp.sb_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:01:50.375703+00:00
-- url     : https://prove2.me/theorems/57f0685b-54c3-505a-a67d-49244252720c
-- title:
--   Cusp: sb comp
-- statement:
--   The Cusp construction uses the sb comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ZariskiLocallyAffineLine.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/ZariskiLocallyAffineLine.lean#L32-L36

import Definitions.hex_cd.hex_7a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_KeyThree
import Definitions.hex_f0.hex_b5.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ZariskiLocallyAffineLine
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem PositivityTheory.ThKEnd.Cusp.sb_comp {X : Type} [TopologicalSpace X] [T2Space X] {φ : X → ℂ} (hφ : φ ∈ SB X) {f g : X → X} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ x, g (f x) = x) : (fun x => φ (f x)) ∈ SB X := by sorry
