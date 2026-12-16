-- Prove2me | Theorems.hex_91.hex_61.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_normalization_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_initial_normalization_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T11:15:15.591136+00:00
-- url     : https://prove2.me/theorems/9161690f-d313-5a61-bbfc-8498db442185
-- title:
--   The initial report emits exactly the surviving sampler births in order
-- statement:
--   The report book maintains valid stamps, and its emission agrees with the grouped initial edits, including deletions and repeated creation of the same key.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_6d.hex_89.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialNormalization

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 850000

namespace AdaptiveRefresh.Main.Reduction

open private initialBirthsFrom from Definitions.hex_6d.hex_89.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialNormalization

theorem scheduler_initial_normalization_specifications :
  (∀ {batches : List PieceBatch} {edit : PieceEdit} {next : List ExpanderPiece}
    (h : applyPieceEdit (batches.map PieceBatch.checkpoint) edit = some next),
    (advancePieceBatches batches edit).map PieceBatch.checkpoint = next) ∧
  (∀ {s : InitialReportBook} {key id : ℕ}
    {next : List ExpanderPiece}
    (valid : applyPieceEdit (s.recover.map PieceBatch.checkpoint) (.eraseEdge key id) = some next),
    ∃ stamp, s.directory key = some stamp) ∧
  (∀ (edits : List PieceEdit),
    let book : InitialReportBook := edits.foldl InitialReportBook.step {}
    0 < book.next ∧ ∀ key stamp, book.directory key = some stamp → 0 < stamp) ∧
  (∀ {s : InitialReportBook}
    (h : s.inBounds) (edit : PieceEdit),
    (s.step edit).inBounds) ∧
  (∀ {s : InitialReportBook} {edit : PieceEdit} {next : List ExpanderPiece}
    (bounds : s.inBounds)
    (valid : applyPieceEdit (s.recover.map PieceBatch.checkpoint) edit = some next),
    (s.step edit).recover = advancePieceBatches s.recover edit) ∧
  (∀ {edits : List PieceEdit} {final : List ExpanderPiece}
    (valid : applyPieceEdits [] edits = some final),
    normalizedInitialEdits edits = initialSamplerEdits (edits.foldl advancePieceBatches [])) ∧
  (∀ (edits : List PieceEdit),
    let book := edits.foldl InitialReportBook.step {}
    (initialBirthsFrom 1 edits).filterMap book.emitBirth = normalizedInitialEdits edits) := by sorry

end AdaptiveRefresh.Main.Reduction
