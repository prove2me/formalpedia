-- Prove2me | Theorems.hex_b1.hex_10.Thm_GlobalTheory_T_depthTable_goodPrimeLeaf
-- name    : GlobalTheory.T.depthTable_goodPrimeLeaf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:21:51.750218+00:00
-- url     : https://prove2.me/theorems/b110136f-1b86-5ee8-a2af-887f27ba72cf
-- title:
--   T: depth Table good Prime Leaf
-- statement:
--   The T construction uses the depth Table good Prime Leaf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/DepthTableGoodPrimeLeafStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/DepthTableGoodPrimeLeafStatement.lean#L6-L7

import Mathlib
import Definitions.hex_9f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DepthTableGoodPrimeLeaf
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_86.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DepthTableGoodPrimeLeafStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.UnitaryBoundIntegral Formalism.L2.DIV Formalism.L2.Pj Formalism.BasicNotions GlobalTheory.GoodDepth NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.depthTable_goodPrimeLeaf : LeafGoodSt := by sorry
