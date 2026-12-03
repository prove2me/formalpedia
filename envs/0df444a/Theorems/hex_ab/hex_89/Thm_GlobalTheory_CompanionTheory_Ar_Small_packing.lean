-- Prove2me | Theorems.hex_ab.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_Small_packing
-- name    : GlobalTheory.CompanionTheory.Ar.Small.packing
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T01:14:22.406805+00:00
-- url     : https://prove2.me/theorems/ab899087-78d9-52a3-a08c-83687ec126bf
-- title:
--   Small: packing
-- statement:
--   The Small construction uses the packing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/PackingAlt.lean#L9-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/PackingAlt.lean#L9-L9

import Mathlib
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_48.hex_08.Def_Development_WeilBound_CoreStatements_RationalSupMetrics_PullRatiosAlgebraic
import Definitions.hex_e3.hex_09.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PackingAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Small Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small

theorem GlobalTheory.CompanionTheory.Ar.Small.packing : PackingStatement := by sorry
