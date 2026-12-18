-- Prove2me | Theorems.hex_61.hex_fa.Thm_GlobalTheory_CountRowByName_row_counts_of_labels
-- name    : GlobalTheory.CountRowByName.row_counts_of_labels
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T00:34:25.751949+00:00
-- url     : https://prove2.me/theorems/61fad7f6-267c-5cfa-8832-a3e0a453a49c
-- title:
--   Count Row By Name: row counts of labels
-- statement:
--   The Count Row By Name construction uses the row counts of labels property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowCountsOfLabels.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowCountsOfLabels.lean#L9-L10

import Mathlib
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_50.hex_13.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodReductionCondition
import Definitions.hex_f8.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RowCountsOfLinkedTies
import Definitions.hex_fd.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowCountsOfLabels
import Theorems.hex_0c.hex_45.Thm_Formalism_MainNotions_G_ExtremalProjector_R1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc
open GlobalTheory GlobalTheory.CountRowByName

theorem GlobalTheory.CountRowByName.row_counts_of_labels : HeckeCharacterZeroLocus.SiegelWeilU.SiegelWeilUnitaryConvergent → ∀ (KP : ∀ B : GlobalTheory.Mem.Base, Fr B.toPre → Prop) (Q Q' : V4.Slot) (Lk : LkT Bundle), (Lg1 KP Q Q' fun S => RL.LabelCondition S Lk) → Lg1 KP Q Q' fun S => R1.CountsIrreducibilityConstants S Lk := by sorry
