-- Prove2me | Theorems.hex_80.hex_d9.Thm_LevelTowerAlt_MuBd_norm_entry_le
-- name    : LevelTowerAlt.MuBd.norm_entry_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:03:35.81612+00:00
-- url     : https://prove2.me/theorems/80d9e089-8905-5cd1-91d1-efbd76ad334b
-- title:
--   Mu Bd: norm entry le
-- statement:
--   The Mu Bd construction uses the norm entry le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/SubmatrixGram.lean#L14-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/SubmatrixGram.lean#L14-L29

import Mathlib
import Definitions.hex_6e.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PGramDetSandwich
import Definitions.hex_15.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_LoewnerDetBound
import Definitions.hex_22.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_IsFrameOverLine
import Definitions.hex_f3.hex_ff.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_SubmatrixGram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Asymptotics
open GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.NineStatements
open scoped ComplexOrder
open LevelTowerAlt LevelTowerAlt.MuBd

theorem LevelTowerAlt.MuBd.norm_entry_le {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} (hH : H.PosSemidef) {c : ℝ}
    (hc : ((c : ℂ) • (1 : Matrix n n ℂ) - H).PosSemidef) (p q : n) : ‖H p q‖ ≤ c := by sorry
