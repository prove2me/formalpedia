-- Prove2me | Theorems.hex_60.hex_5f.Thm_LateralTheory_E_StandardEtaleChartsMultivariableHensel_goal_of
-- name    : LateralTheory.E.StandardEtaleChartsMultivariableHensel.goal_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:17:39.524626+00:00
-- url     : https://prove2.me/theorems/605f3b66-4b18-53da-9fdc-86c685e2239b
-- title:
--   Standard Etale Charts Multivariable Hensel: goal of
-- statement:
--   The Standard Etale Charts Multivariable Hensel construction uses the goal of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StandardChartsLineOne.lean#L60-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StandardChartsLineOne.lean#L60-L77

import Definitions.hex_71.hex_ff.Def_Development_EtaleCohomology_EtaleSheaves_ChartSurjCut
import Definitions.hex_24.hex_be.Def_Development_EtaleCohomology_EtaleSheaves_StandardChartsLineOne
import Theorems.hex_cc.hex_83.Thm_LateralTheory_E_ChartSurjCut_goal_of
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
open LateralTheory LateralTheory.E LateralTheory.E.StandardEtaleChartsMultivariableHensel

theorem LateralTheory.E.StandardEtaleChartsMultivariableHensel.goal_of (hMV : MV) (hC : StdCharts) (hF : LateralTheory.E.LineOneCut.FibCover) (hA : ChartAcyc)
    (hR : LateralTheory.E.ChartSurjCut.Root) (hL : LateralTheory.E.ChartSurjCut.LCIso) (hT : Heart) : LineOne := by sorry
