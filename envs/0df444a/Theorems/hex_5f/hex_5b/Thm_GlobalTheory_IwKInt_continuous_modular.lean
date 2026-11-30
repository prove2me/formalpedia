-- Prove2me | Theorems.hex_5f.hex_5b.Thm_GlobalTheory_IwKInt_continuous_modular
-- name    : GlobalTheory.IwKInt.continuous_modular
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:13:36.480352+00:00
-- url     : https://prove2.me/theorems/5f5bbed8-5605-44ea-86ca-cdb25b64f54e
-- title:
--   Iw KInt: continuous modular
-- statement:
--   The Iw KInt construction uses the continuous modular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralMulRight.lean#L15-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralMulRight.lean#L15-L29

import Mathlib
import Definitions.hex_8f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureClosedCompactDecomp
import Definitions.hex_64.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralMulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IwKInt
open MeasureTheory MeasureTheory.Measure Topology Filter
open scoped NNReal ENNReal Pointwise
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]

theorem GlobalTheory.IwKInt.continuous_modular : Continuous (modularCharacterFun : G → ℝ≥0) := by sorry
