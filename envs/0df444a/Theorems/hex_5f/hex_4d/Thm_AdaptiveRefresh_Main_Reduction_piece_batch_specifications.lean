-- Prove2me | Theorems.hex_5f.hex_4d.Thm_AdaptiveRefresh_Main_Reduction_piece_batch_specifications
-- name    : AdaptiveRefresh.Main.Reduction.piece_batch_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-15T20:47:37.739313+00:00
-- url     : https://prove2.me/theorems/5f4dd0da-63cb-56f7-b015-8f506e2314ae
-- title:
--   Correctness of batching expander edits and counting their encoded records
-- statement:
--   Replaying edits on batches gives the same decomposition checkpoints as applying the edits directly. Surviving batches come from a prior piece or from a creation record. Valid deletion batches remove exactly their listed edges, and decoding an edit stream accounts for every encoded record.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_94.hex_20.Def_AdaptiveRefresh_Main_Reduction_PieceBatches

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- A child starts at an existing piece or at a new piece introduced by this frame.
Deletions are accumulated in reverse arrival order. -/
theorem piece_batch_specifications :
  (∀ (edits : List PieceEdit) (initial : List PieceBatch)
    (onlyBirths : ∀ edit ∈ edits, edit.isBirth)
    (noDeletions : ∀ b ∈ initial, b.erasedRev = []),
    ∀ b ∈ edits.foldl advancePieceBatches initial, b.erasedRev = []) ∧
  (∀ (batch : PieceBatch),
    batch.checkpoint.live.Sublist batch.start.live) ∧
  (∀ {batches : List PieceBatch} {edits : List PieceEdit}
    {pieces : List ExpanderPiece}
    (h : applyPieceEdits (batches.map PieceBatch.checkpoint) edits = some pieces),
    (edits.foldl advancePieceBatches batches).map PieceBatch.checkpoint = pieces) ∧
  (∀ {batches : List PieceBatch} {edits : List PieceEdit}
    {batch : PieceBatch} (hb : batch ∈ edits.foldl advancePieceBatches batches),
    (∃ prev ∈ batches, batch.start = prev.start) ∨
      ∃ key parent edges, PieceEdit.create key parent edges ∈ edits ∧
        batch.start = newPiece key parent edges) ∧
  (∀ {C φ : ℝ} {n m : ℕ} {old : List ExpanderPiece}
    {frame : Snapshot} {rest : List Snapshot}
    (h : ValidDecompositionTrace C φ n m old (frame :: rest)),
    ∃ edits batches,
      decodeEdits frame.H.length frame.H = some edits ∧
      batches = edits.foldl advancePieceBatches (old.map initialPieceBatch) ∧
      ValidDecomposition C φ n m frame.G (batches.map PieceBatch.checkpoint) ∧
      ValidDecompositionTrace C φ n m (batches.map PieceBatch.checkpoint) rest) ∧
  (∀ (n m : ℕ) (G : Graph) (id : ℕ),
    deliverDeletionIDs n m G [id] = deliver n m 0 true G ([1, id], [])) ∧
  (∀ {n m : ℕ} {G H : Graph} {ids : List ℕ}
    (hG : ValidGraph n G) (h : deliverDeletionIDs n m G ids = some H),
    ValidGraph n H ∧ H.length + ids.length = G.length) ∧
  (∀ (n m : ℕ) (G : Graph) (id : ℕ),
    deliverDeletionBatch n m G ([1, id], []) = deliver n m 0 true G ([1, id], [])) ∧
  (∀ {P : OnlineProgram} {n m T : ℕ} {ε : ℝ}
    {G₀ : Graph} {S : Strategy} {ω : ℕ → ℝ} {s : InteractionState}
    (hDeliver : ∀ hist, deliverDeletionBatch n m s.G (S hist) =
      deliver n m 0 true s.G (S hist)),
    batchOnlineStep P n m T ε G₀ S ω s = onlineStep P n m 0 T ε G₀ true S ω s) ∧
  (∀ {fuel : ℕ} {rows : Graph} {edits : List PieceEdit}
    (h : decodeEdits fuel rows = some edits),
    (edits.map pieceEditRecords).sum = rows.length) := by sorry

end AdaptiveRefresh.Main.Reduction
