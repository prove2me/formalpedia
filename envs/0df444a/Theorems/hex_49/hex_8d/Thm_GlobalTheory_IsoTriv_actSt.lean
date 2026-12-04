-- Prove2me | Theorems.hex_49.hex_8d.Thm_GlobalTheory_IsoTriv_actSt
-- name    : GlobalTheory.IsoTriv.actSt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:55:17.908792+00:00
-- url     : https://prove2.me/theorems/498d8ba7-ba54-5faa-971f-72e9346e2afe
-- title:
--   Iso Triv: act St
-- statement:
--   The Iso Triv construction uses the act St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ActionLinearLogCoordinatesIntegral.lean#L15-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ActionLinearLogCoordinatesIntegral.lean#L15-L66

import Mathlib
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvIsIntMapMap
import Definitions.hex_a1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetFactorDepthInChartChartIndependent
import Definitions.hex_fa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsFormalBiextMap
import Definitions.hex_9b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActionLinearLogCoordinatesIntegral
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
open GlobalTheory GlobalTheory.IsoTriv
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory.LawLog ReciprocityTheory.ChartRestriction.G.TB

theorem GlobalTheory.IsoTriv.actSt : ActSt := by sorry
