-- Prove2me | Theorems.hex_a7.hex_56.Thm_GlobalTheory_CircleArc_range_par
-- name    : GlobalTheory.CircleArc.range_par
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:44:16.901272+00:00
-- url     : https://prove2.me/theorems/a7566732-2654-5be2-825a-3fda48830481
-- title:
--   Circle Arc: range par
-- statement:
--   The Circle Arc construction uses the range par property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RotationInvariantMeasureUnitCircleArc.lean#L29-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RotationInvariantMeasureUnitCircleArc.lean#L29-L39

import Mathlib
import Definitions.hex_20.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlkExt
import Definitions.hex_d3.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RotationInvariantMeasureUnitCircleArc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.Tube
open scoped InnerProductSpace ENNReal ComplexConjugate NNReal
noncomputable section
open GlobalTheory GlobalTheory.CircleArc
attribute [local instance] GlobalTheory.CircleArc.factTwoPiPos

theorem GlobalTheory.CircleArc.range_par : Set.range par = {z | ‖z‖ = 1} := by sorry
