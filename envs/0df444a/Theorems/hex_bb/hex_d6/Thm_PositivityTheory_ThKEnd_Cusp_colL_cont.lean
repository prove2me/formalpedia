-- Prove2me | Theorems.hex_bb.hex_d6.Thm_PositivityTheory_ThKEnd_Cusp_colL_cont
-- name    : PositivityTheory.ThKEnd.Cusp.colL_cont
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:12:50.183487+00:00
-- url     : https://prove2.me/theorems/bbd604a5-598f-5416-a09a-cad6110c5e0f
-- title:
--   Cusp: col L cont
-- statement:
--   The Cusp construction uses the col L cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/LocalFieldT2Space.lean#L68-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/CuspidalAverages/LocalFieldT2Space.lean#L68-L73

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

theorem PositivityTheory.ThKEnd.Cusp.colL_cont (i : Fin d) {ρ : Matrix (Fin n) (Fin d) k → Fin d → k} {Y₀ : Matrix (Fin n) (Fin d) k} (h : ContinuousAt ρ Y₀) (v) :
    ContinuousAt (fun p : Matrix (Fin n) (Fin d) k × Matrix (Fin n) (Fin d) k => colL i (ρ p.1) p.2) (Y₀, v) := by sorry
