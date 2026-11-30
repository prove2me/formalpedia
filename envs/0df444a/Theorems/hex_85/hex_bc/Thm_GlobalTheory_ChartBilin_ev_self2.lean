-- Prove2me | Theorems.hex_85.hex_bc.Thm_GlobalTheory_ChartBilin_ev_self2
-- name    : GlobalTheory.ChartBilin.ev_self2
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:43:11.646555+00:00
-- url     : https://prove2.me/theorems/85bc0bca-e5d1-5500-a3ff-3cabaa49f0c2
-- title:
--   Chart Bilin: ev self2
-- statement:
--   The Chart Bilin construction uses the ev self2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/ExistsBiadditiveSeriesJetEqOfBiadditiveJet.lean#L85-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/ExistsBiadditiveSeriesJetEqOfBiadditiveJet.lean#L85-L91

import Mathlib
import Definitions.hex_d4.hex_10.Def_Development_AbelianVarietyTheory_Definitions_TwoChartAtlas_AdditionLawSecondIdentity
import Definitions.hex_fa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsFormalBiextMap
import Definitions.hex_f5.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FormalCompApplyEqMvPowerSeriesSubst
import Definitions.hex_fe.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_PderivSecondEvFirstPointEqZero
import Definitions.hex_8e.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_JetEqBilinearSeriesOfBiadditiveStatement
import Definitions.hex_21.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_MvPowerSeriesJetEqCalculus
import Definitions.hex_ed.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FormalGroupLogEndomorphismLinear
import Definitions.hex_7a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsBiadditiveSeriesJetEqOfBiadditiveJet
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open ReciprocityTheory.ChartRestriction.G.TB (dLin IsInvPair)
open GlobalTheory.ChartCmp GlobalTheory.FBMap
open GlobalTheory GlobalTheory.ChartBilin
variable {k : Type} [CommRing k] {d : ℕ}

theorem GlobalTheory.ChartBilin.ev_self2 (f : PS k 2 d) : ev (n := 2) ![pt k d 0, pt k d 1] f = f := by sorry
