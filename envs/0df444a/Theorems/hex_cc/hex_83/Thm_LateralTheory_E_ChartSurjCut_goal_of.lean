-- Prove2me | Theorems.hex_cc.hex_83.Thm_LateralTheory_E_ChartSurjCut_goal_of
-- name    : LateralTheory.E.ChartSurjCut.goal_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:14:49.689875+00:00
-- url     : https://prove2.me/theorems/cc8395f2-a727-52d7-8b02-f57a96e48b86
-- title:
--   Chart Surj Cut: goal of
-- statement:
--   The Chart Surj Cut construction uses the goal of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartSurjCut.lean#L24-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartSurjCut.lean#L24-L40

import Definitions.hex_49.hex_95.Def_Development_EtaleCohomology_EtaleSheaves_LineOneCut
import Definitions.hex_71.hex_ff.Def_Development_EtaleCohomology_EtaleSheaves_ChartSurjCut
import Theorems.hex_93.hex_80.Thm_LateralTheory_E_LineOneCut_goal_of
import Theorems.hex_86.hex_ad.Thm_LateralTheory_E_t_E2Cut_goal_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.LineOneCut
open LateralTheory LateralTheory.E LateralTheory.E.ChartSurjCut

theorem LateralTheory.E.ChartSurjCut.goal_of (hR : Root) (hL : LCIso) (hT : LCSurj) : ChartSurj := by sorry
