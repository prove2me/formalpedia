-- Prove2me | Theorems.hex_d0.hex_a6.Thm_GlobalTheory_Diag_PG_DatumModel_exists_datum
-- name    : GlobalTheory.Diag.PG.DatumModel.exists_datum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:38:13.126486+00:00
-- url     : https://prove2.me/theorems/d0a6fc06-420d-51d1-8814-dd55a9fcf1f0
-- title:
--   Datum Model: exists datum
-- statement:
--   The Datum Model construction uses the exists datum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/CosetExpUnique.lean#L555-L676
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/CosetExpUnique.lean#L555-L676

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
set_option maxHeartbeats 1600000

theorem GlobalTheory.Diag.PG.DatumModel.exists_datum (eps CD CG : ℝ) (h0 : 0 < eps) (h1 : eps < 1 / 52) (hCD : 0 ≤ CD) (hCG : 0 < CG) :
    ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∃ (D : D7) (eta : ℝ) (J : ℕ), J + 1 ≤ D.R.e ∧ D.host.TT.card = 2 ^ (D.R.e - J) ∧
      Glob D x eps CD 9 1 ∧ Nodes D x eps ∧ OneScaleDatum D x eps eta J ∧ Labels D x eps CG := by sorry
