-- Prove2me | Theorems.hex_6f.hex_f9.Thm_GlobalTheory_IsoTriv_GaugeBiadd_biadd_of_add_of_act
-- name    : GlobalTheory.IsoTriv.GaugeBiadd.biadd_of_add_of_act
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:24:42.088519+00:00
-- url     : https://prove2.me/theorems/6ff93e00-eaaa-57a7-9290-3a14b0c99b86
-- title:
--   Gauge Biadd: biadd of add of act
-- statement:
--   The Gauge Biadd construction uses the biadd of add of act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CanonGaugeBiadditiveOfLogSumActionLinear.lean#L94-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CanonGaugeBiadditiveOfLogSumActionLinear.lean#L94-L150

import Mathlib
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvIsIntMapMap
import Definitions.hex_05.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonGaugeBiadditiveOfLogSumActionLinear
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
open GlobalTheory GlobalTheory.IsoTriv GlobalTheory.IsoTriv.GaugeBiadd
open MvPowerSeries
open ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.LawLog
open ReciprocityTheory.ChartRestriction.G.TB (dAct)

theorem GlobalTheory.IsoTriv.GaugeBiadd.biadd_of_add_of_act : AddSt → ActSt → BiaddSt := by sorry
