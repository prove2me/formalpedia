-- Prove2me | Theorems.hex_59.hex_a3.Thm_MindUploadingTheory_consistent_cut_keeps_exactly_inflight_messages
-- name    : MindUploadingTheory.consistent_cut_keeps_exactly_inflight_messages
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:52:42.176729+00:00
-- url     : https://prove2.me/theorems/59a34984-8641-50e7-8d83-656118f930c2
-- title:
--   The cut contains all and only sent-but-unreceived message IDs
-- statement:
--   With initially empty channels, unique message IDs for each send/receive, and every receive causally preceded by its send, a downward-closed cut has no orphan receive. Its operationally computed pending set is exactly the IDs sent inside the cut and not yet received there. Any message payload, destination and FIFO position needed by the transition semantics must also be captured, rather than reconstructed from an ID without its data.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, 2026-11-30, C17. Explicit finite-trace model authorized on 2026-12-02. https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU

import Definitions.hex_d2.hex_7c.Def_MUT_ConsistentSnapshots

namespace MindUploadingTheory

theorem consistent_cut_keeps_exactly_inflight_messages
    {E M : Type} [PartialOrder E] [DecidableEq E] [DecidableEq M]
    (action : E → MUTMessageAction M) (events : List E) (K : Finset E)
    (horder : events.Pairwise (fun e f => ¬ f ≤ e))
    (hcut : MUTCutClosed events K)
    (hsend : ∀ e ∈ events, ∀ f ∈ events, ∀ m,
      action e = .send m → action f = .send m → e = f)
    (hrecv : ∀ e ∈ events, ∀ f ∈ events, ∀ m,
      action e = .receive m → action f = .receive m → e = f)
    (hcausal : ∀ e ∈ events, ∀ m, action e = .receive m →
      ∃ f ∈ events, action f = .send m ∧ f < e) :
    let before := mutCutBefore events K
    mutMessageReceives action before ⊆ mutMessageSends action before ∧
    mutPendingMessages action before =
      mutMessageSends action before \ mutMessageReceives action before ∧
    (∀ m, m ∈ mutPendingMessages action before ↔
      (∃ e ∈ events, e ∈ K ∧ action e = .send m) ∧
      ¬ (∃ e ∈ events, e ∈ K ∧ action e = .receive m)) := by sorry

end MindUploadingTheory
