-- Prove2me | Theorems.hex_c8.hex_c2.Thm_GlobalTheory_Diag_PG_DatumModel_thresh_conseq
-- name    : GlobalTheory.Diag.PG.DatumModel.thresh_conseq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:39:44.002625+00:00
-- url     : https://prove2.me/theorems/c8c24bf7-155b-558a-8883-b331ba0442ee
-- title:
--   Datum Model: thresh conseq
-- statement:
--   The Datum Model construction uses the thresh conseq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/CosetExpUnique.lean#L678-L722
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/CosetExpUnique.lean#L678-L722

import Mathlib
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_23.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SmallHostRootDiscriminantLe
import Definitions.hex_12.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OneScaleDatumRelabelRec
import Definitions.hex_c6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InhabitedAtLargeScale
import Definitions.hex_86.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CosetExpUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.DatumModel
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField GlobalTheory.Diag.PG.Inhab

theorem GlobalTheory.Diag.PG.DatumModel.thresh_conseq {D : D7} {x eps eta : ℝ} (he : 0 < eta) (T : Thresholds D x eps eta) (hD : 0 ≤ (D.s.Del : ℝ)) :
    (D.R.k : ℝ) * x ^ ((11 : ℝ) / 2) ≤ Real.exp (x ^ (eps / 3)) ∧ 2 * x ^ ((11 : ℝ) / 2) ≤ aC x eps ∧
      2 * bpC x eps ≤ bx x eps ∧ 4 * bpC x eps ≤ aC x eps ∧ 2 * aC x eps ≤ bx x eps ^ 2 ∧
      (D.R.N D.R.m : ℝ) + 4 * (4 * (D.R.k : ℝ) * (D.s.Del : ℝ)) + 1 ≤ bpC x eps / x ∧ 0 < eps := by sorry
