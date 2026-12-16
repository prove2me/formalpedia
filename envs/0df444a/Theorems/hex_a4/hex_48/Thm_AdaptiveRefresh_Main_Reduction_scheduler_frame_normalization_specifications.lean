-- Prove2me | Theorems.hex_a4.hex_48.Thm_AdaptiveRefresh_Main_Reduction_scheduler_frame_normalization_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_frame_normalization_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T08:12:13.170997+00:00
-- url     : https://prove2.me/theorems/a448b102-2326-5dc3-8de1-3f4b48640381
-- title:
--   The scheduler's removal scan and replay preserve the decomposition edits
-- statement:
--   The forward scan records each key's final removal. Replay from this table keeps the surviving edits, produces the same batches, and stays within the frame record budget.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_d4.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameNormalization

set_option autoImplicit false
open private isRemoval wasRemoved from Definitions.hex_d4.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameNormalization

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_frame_normalization_specifications :
  (∀ (edits : List PieceEdit) (key : ℕ),
    wasRemoved edits key = true ↔ PieceEdit.remove key ∈ edits) ∧
  (∀ (key : ℕ) (edits : List PieceEdit),
    lastRemovalRank key edits ≤ frameRecordCount edits) ∧
  (∀ (key : ℕ) (edits : List PieceEdit),
    lastRemovalRank key edits = 0 ↔ PieceEdit.remove key ∉ edits) ∧
  (∀ (edit : PieceEdit) (rest : List PieceEdit),
    frameRecordCount rest < frameRecordCount (edit :: rest)) ∧
  (∀ (key : ℕ) (rest : List PieceEdit) (edit : PieceEdit)
    (notRemoval : isRemoval key edit = false),
    let rank := lastRemovalRank key (edit :: rest)
    (0 < rank ∧ rank < frameRecordCount (edit :: rest)) ↔ wasRemoved rest key = true) ∧
  (∀ (key : ℕ) (rest : List PieceEdit),
    lastRemovalRank key (.remove key :: rest) = frameRecordCount (.remove key :: rest) ↔
      PieceEdit.remove key ∉ rest) ∧
  (∀ (edit : PieceEdit) (rest : List PieceEdit),
    let table := fun key => lastRemovalRank key (edit :: rest)
    let next := match edit with
      | .remove key => if table key = frameRecordCount (edit :: rest) then Function.update table key 0 else table
      | _ => table
    next = fun key => lastRemovalRank key rest) ∧
  (∀ (edits : List PieceEdit) (table : ℕ → ℕ) (key : ℕ),
    scanRemovalRanks edits table key =
      if lastRemovalRank key edits = 0 then table key else lastRemovalRank key edits) ∧
  (∀ (edits : List PieceEdit) (batches : List PieceBatch),
    (frameRemovalEdits edits).foldl advancePieceBatches batches = survivingOldBatches edits batches) ∧
  (∀ (edit : PieceEdit) (rest : List PieceEdit) (batches : List PieceBatch),
    advanceFrameReplay ⟨frameRecordCount (edit::rest), fun key => lastRemovalRank key (edit::rest), batches⟩ edit =
      ⟨frameRecordCount rest, fun key => lastRemovalRank key rest,
        match edit with
        | .remove _ => batches
        | .eraseEdge key _ | .create key _ _ =>
          if wasRemoved rest key then batches else advancePieceBatches batches edit⟩) ∧
  (∀ (edit : PieceEdit) (rest : List PieceEdit) (batches : List PieceBatch),
    advanceFrameReplay
      ⟨frameRecordCount (edit::rest),(fun key => lastRemovalRank key (edit::rest)),survivingOldBatches (edit::rest) batches⟩ edit =
    ⟨frameRecordCount rest,(fun key => lastRemovalRank key rest),survivingOldBatches rest (advancePieceBatches batches edit)⟩) ∧
  (∀ (batches : List PieceBatch) (rest : List PieceEdit) (key id : ℕ)
    {next : List ExpanderPiece}
    (valid : applyPieceEdit (batches.map PieceBatch.checkpoint) (.eraseEdge key id) = some next)
    (kept : .remove key ∉ rest),
    ∃ b ∈ survivingOldBatches (.eraseEdge key id::rest) batches,
      b.start.key = key ∧ ∃ e ∈ b.checkpoint.live, e.id = id) ∧
  (∀ (edits : List PieceEdit) (batches : List PieceBatch),
    edits.foldl advanceFrameReplay ⟨frameRecordCount edits,fun key => lastRemovalRank key edits,batches⟩ =
      ⟨0,(fun _ => 0),(survivingFrameEdits edits).foldl advancePieceBatches batches⟩) ∧
  (∀ (edits : List PieceEdit) (batches : List PieceBatch),
    edits.foldl advanceFrameScan ⟨frameRecordCount edits,(fun _ => 0),batches⟩ =
      ⟨0,(fun key => lastRemovalRank key edits),survivingOldBatches edits batches⟩) ∧
  (∀ (edits : List PieceEdit) (batches : List PieceBatch),
    (survivingFrameEdits edits).foldl advancePieceBatches (survivingOldBatches edits batches) =
      edits.foldl advancePieceBatches batches) ∧
  (∀ (edits : List PieceEdit) (key : ℕ),
    PieceEdit.remove key ∉ survivingFrameEdits edits) ∧
  (∀ (edits : List PieceEdit),
    (survivingFrameEdits edits).Sublist edits) ∧
  (∀ (edits : List PieceEdit),
    edits.length ≤ frameRecordCount edits) ∧
  (∀ {fuel : ℕ} {rows : Graph} {edits : List PieceEdit}
    (decoded : decodeEdits fuel rows = some edits),
    edits.length + (survivingFrameEdits edits).length ≤ 2*rows.length) ∧
  (∀ {C φ : ℝ} {n m : ℕ} {G : Graph}
    {edits : List PieceEdit} {batches : List PieceBatch}
    (valid : ValidDecomposition C φ n m G ((edits.foldl advancePieceBatches batches).map PieceBatch.checkpoint))
    {key : ℕ} {parents : List ℕ} {edges : Graph}
    (kept : PieceEdit.create key parents edges ∈ survivingFrameEdits edits),
    ValidGraph parents.length edges ∧ UnweightedInput edges) ∧
  (∀ {batches : List PieceBatch} {edits : List PieceEdit}
    {batch : PieceBatch} (hb : batch ∈ edits.foldl advancePieceBatches batches),
    (∃ prev ∈ batches, batch.start = prev.start ∧ PieceEdit.remove batch.start.key ∉ edits) ∨
      ∃ key parent edges, PieceEdit.create key parent edges ∈ edits ∧
        batch.start = newPiece key parent edges) := by sorry

end AdaptiveRefresh.Main.Reduction
