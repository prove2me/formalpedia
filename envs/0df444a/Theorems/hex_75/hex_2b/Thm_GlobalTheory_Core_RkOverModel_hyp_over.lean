-- Prove2me | Theorems.hex_75.hex_2b.Thm_GlobalTheory_Core_RkOverModel_hyp_over
-- name    : GlobalTheory.Core.RkOverModel.hyp_over
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:36:14.564711+00:00
-- url     : https://prove2.me/theorems/752bf79a-1811-5b52-8577-3da631ed91ce
-- title:
--   Rk Over Model: hyp over
-- statement:
--   The Rk Over Model construction uses the hyp over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/HypOver.lean#L512-L519
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/HypOver.lean#L512-L519

import Mathlib
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RankConditionRankOneIffEqZero
import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_e7.hex_7d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowGat
import Definitions.hex_8d.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowW
import Definitions.hex_bc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyRecordOfLocStage
import Definitions.hex_17.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HypOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.RkOverModel
open Formalism.BasicNotions GlobalTheory.Core.Rk GlobalTheory.Core.Rk.FamInh

theorem GlobalTheory.Core.RkOverModel.hyp_over (p p' : LvP) :
    HypAll (fun _ => Pts) (fun _ F => F = fam p (fun _ => 0) 0) (fun _ F => F) (fun ε F => F.RKRoomOver (cls p' 0 1) ε) ∧
    ¬ HypEx (fun _ => Pts) (fun _ F => F = fam p (fun _ => 0) 1) (fun _ F => F) (fun ε F => F.RKRoomOver (cls p' 0 0) ε) := by sorry
