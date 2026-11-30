-- Prove2me | Theorems.hex_96.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_Giv_unifRestrict
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.unifRestrict
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:24:06.639631+00:00
-- url     : https://prove2.me/theorems/9664a940-6c85-5dc0-9fa5-8ca8732ec43a
-- title:
--   Giv: unif Restrict
-- statement:
--   The Giv construction uses the unif Restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/UniformRestrictionStatementHolds.lean#L406-L415
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/UniformRestrictionStatementHolds.lean#L406-L415

import Mathlib
import Definitions.hex_ba.hex_eb.Def_ReciprocityTheory_AnalyticForms_LeviForms_UnifInt
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_5f.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PHyperplaneDivisible
import Definitions.hex_1d.hex_15.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformRestrictionStatementHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GlobalTheory.CompanionTheory.Ar.Giv.Restrict ReciprocityTheory.AnForm.M.SimpleNormalCrossingSliceCharts

theorem GlobalTheory.CompanionTheory.Ar.Giv.unifRestrict : UnifRestrictStatement := by sorry
