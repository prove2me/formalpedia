-- Prove2me | Theorems.hex_56.hex_b8.Thm_PositivityTheory_ThKEnd_Cusp_sb_sq
-- name    : PositivityTheory.ThKEnd.Cusp.sb_sq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:12:05.157789+00:00
-- url     : https://prove2.me/theorems/56b8feea-1884-57c9-89bb-39f8402cbf88
-- title:
--   Cusp: sb sq
-- statement:
--   The Cusp construction uses the sb sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/LocalFieldT2Space.lean#L75-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/LocalFieldT2Space.lean#L75-L78

import Definitions.hex_f0.hex_b5.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ZariskiLocallyAffineLine
import Definitions.hex_89.hex_fb.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_LocalFieldT2Space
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
set_option linter.style.haveILetI false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp
open Filter Topology GlobalTheory.WeilM Matrix
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ}

theorem PositivityTheory.ThKEnd.Cusp.sb_sq {φ : Matrix (Fin n) (Fin d) k → ℂ} (hφ : φ ∈ SB _) (C : Matrix (Fin n) (Fin d) k →ₗ[k] Matrix (Fin n) (Fin d) k)
    (hc : Continuous C) (h : ∀ v, C (C v) = 0) : (fun y => φ (y + C y)) ∈ SB (Matrix (Fin n) (Fin d) k) := by sorry
