-- Prove2me | Theorems.hex_66.hex_04.Thm_QEC_Coding_BDL26RXErrorPullback_snapshot_entry_eq
-- name    : QEC.Coding.BDL26RXErrorPullback.snapshot_entry_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T10:03:33.441743+00:00
-- url     : https://prove2.me/theorems/66045e27-9d0d-4bec-8bff-46824d785c4b
-- title:
--   BDL26 RXError Pullback: snapshot entry eq
-- statement:
--   The BDL26 RXError Pullback construction uses the snapshot entry eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXErrorPullback.lean#L308-L314
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RXErrorPullback.lean#L308-L314

import Definitions.hex_05.hex_52.Def_QEC_Coding_FiniteAlternatingConstruction_RXCohomology_Indexed
import Definitions.hex_1b.hex_f2.Def_QEC_Coding_FiniteAlternatingConstruction_FiniteCohomology
import Definitions.hex_42.hex_0d.Def_QEC_Coding_FiniteAlternatingConstruction_RXErrorPullback_EmbeddedReadout
import Definitions.hex_09.hex_0f.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_CanonicalHistoryMarks_Snapshots
import Definitions.hex_51.hex_a7.Def_QEC_Coding_FiniteAlternatingConstruction_RXErrorPullback
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RXErrorPullback
open Classical BDL26FiniteTannerSquare BDL26DecodingGraph BDL26IndexedDecoder
open BDL26RZMap1CoordinateBridge BDL26RXCohomology BDL26AlternatingCochain
open BDL26RZCohomology (mem_cocycle_iff mem_boundary_iff)
open MultiscaleDecoder BDL26OwnerIncidenceMasks
variable (S : OddScale) (depth : Nat) (i : StepIndex depth)
variable (n : Nat) (sigma : BDL26CanonicalHistoryMarks.Input S n) (k : StepIndex n)

theorem QEC.Coding.BDL26RXErrorPullback.snapshot_entry_eq (h : (LevelTwoHistory.physicalStep k).val % 2 = 0) :
    BDL26CanonicalHistoryMarks.entryAt S n sigma k.succ =
      CorrectionHistoryEntry.step k
        (LevelTwoHistory.suffixOutput (indexedDecoderData S (n + 2)) k
          (BDL26RXDecoderAdapter.rxStepOutput S (n + 2) (LevelTwoHistory.physicalStep k) h
            (BDL26CanonicalHistoryMarks.inputAt S n sigma k.succ))) := by sorry
