-- Prove2me | Theorems.hex_6a.hex_45.Thm_GlobalTheory_CubicalGlue_isOpen_cov
-- name    : GlobalTheory.CubicalGlue.isOpen_cov
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:33:23.944059+00:00
-- url     : https://prove2.me/theorems/6a4559ef-09ef-437b-a45b-9b35103d02e0
-- title:
--   Cubical Glue: is Open cov
-- statement:
--   The Cubical Glue construction uses the is Open cov property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CubicalMetricLocalToGlobal.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CubicalMetricLocalToGlobal.lean#L16-L17

import Mathlib
import Definitions.hex_cb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricDeterminedByCurvatureZeroSectionStatement
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_be.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubicalMetricLocalToGlobal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CubicalGlue
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem GlobalTheory.CubicalGlue.isOpen_cov {U : Set E} (hU : IsOpen U) : IsOpen (cov U g) := by sorry
