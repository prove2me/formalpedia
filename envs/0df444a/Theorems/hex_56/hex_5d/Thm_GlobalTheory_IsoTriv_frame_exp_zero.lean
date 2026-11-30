-- Prove2me | Theorems.hex_56.hex_5d.Thm_GlobalTheory_IsoTriv_frame_exp_zero
-- name    : GlobalTheory.IsoTriv.frame_exp_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:25:45.769439+00:00
-- url     : https://prove2.me/theorems/565d4975-d9a3-526c-8719-a360fd3b98b5
-- title:
--   Iso Triv: frame exp zero
-- statement:
--   The Iso Triv construction uses the frame exp zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameSeriesExpSumOfActionLinearLogUnit.lean#L42-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameSeriesExpSumOfActionLinearLogUnit.lean#L42-L54

import Mathlib
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvIsIntMapMap
import Definitions.hex_9e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameSeriesExpSumOfActionLinearLogUnit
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
open ReciprocityTheory.ChartRestriction.G.TB (dAct)

theorem GlobalTheory.IsoTriv.frame_exp_zero {C : Type} [CommRing C] [Algebra ℚ C] {σ : Type} :
    PowerSeries.subst (0 : MvPowerSeries σ C) (PowerSeries.exp C) = 1 := by sorry
