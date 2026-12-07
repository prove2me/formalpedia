-- Prove2me | Theorems.hex_77.hex_9d.Thm_GlobalTheory_NRows_Model_goodIdempotent_of_goodProjector
-- name    : GlobalTheory.NRows.Model.goodIdempotent_of_goodProjector
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:11:27.313627+00:00
-- url     : https://prove2.me/theorems/779d1a94-4b21-5cb1-932b-9422a14f4a78
-- title:
--   Model: good Idempotent of good Projector
-- statement:
--   The Model construction uses the good Idempotent of good Projector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/UnitaryRealisationReadingOfIdempotentActsViaLeve.lean#L64-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/UnitaryRealisationReadingOfIdempotentActsViaLeve.lean#L64-L65

import Mathlib
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_8c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TPeriodInt
import Definitions.hex_6e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JointCondOfDefinite
import Definitions.hex_5a.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnitaryRealisationReadingOfIdempotentActsViaLeve
import Theorems.hex_39.hex_e6.Thm_GlobalTheory_NRows_goodIdempotent_of_goodProjector

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NRows GlobalTheory.NRows.Model
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.RowCopy

theorem GlobalTheory.NRows.Model.goodIdempotent_of_goodProjector {D : D7} (h : ArithmeticCylinders.Conclusion4 D) : GoodIdempotentFixesLocalisationForms D := by sorry
