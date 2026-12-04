-- Prove2me | Theorems.hex_ce.hex_5b.Thm_GlobalTheory_Diag_PG_Model_big_nums
-- name    : GlobalTheory.Diag.PG.Model.big_nums
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:40:23.484487+00:00
-- url     : https://prove2.me/theorems/ce5b7525-09cf-5fbf-9df6-8f49d1c185b5
-- title:
--   Model: big nums
-- statement:
--   The Model construction uses the big nums property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/CosetExpUnique.lean#L404-L452
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/CosetExpUnique.lean#L404-L452

import Mathlib
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_23.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SmallHostRootDiscriminantLe
import Definitions.hex_12.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OneScaleDatumRelabelRec
import Definitions.hex_c6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InhabitedAtLargeScale
import Definitions.hex_86.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CosetExpUnique
import Theorems.hex_c3.hex_4d.Thm_GlobalTheory_Diag_PG_Wit_big_nums

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.Model
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ NumberField
variable {R : Ranks} {x eps : ℝ} {Del h : ℕ}

theorem GlobalTheory.Diag.PG.Model.big_nums (R : Ranks) (Del h : ℕ) (hm : (R.m : ℝ) = P 119925) (hf : (R.f : ℝ) = P 489601) (hk : (R.k : ℝ) = P 1092000)
    (ht : R.t = 4 * R.k + 1) (hD : (Del : ℝ) = P 32000000) (hh : (h : ℝ) = P 24000000) :
    Num R (P 240000) (1 / 200) Del h ∧
    (∀ lrd, Real.log 2 ≤ lrd → lrd ≤ P 600 → RankNums (P 240000) (1 / 200) 20 R.m R.f R.k lrd Del) ∧
    P 240000 ^ ((1 : ℝ) / 200 / 100) * (R.r : ℝ) ^ 19 * (R.f : ℝ) ^ 5 * P 240000 ^ ((1 : ℝ) / 200) ≤ 2 * h := by sorry
