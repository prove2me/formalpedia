-- Prove2me | Theorems.hex_b6.hex_92.Thm_MindUploadingTheory_consistent_cut_realizes_reachable_snapshot
-- name    : MindUploadingTheory.consistent_cut_realizes_reachable_snapshot
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:52:59.774748+00:00
-- url     : https://prove2.me/theorems/b6921b90-b488-58e7-b852-552d9b3e1785
-- title:
--   A consistent cut is an executable snapshot and resumable prefix
-- statement:
--   Given a legal causally ordered execution, linearly ordered events within each process, a downward-closed recorded cut, and the explicit independent-exchange contract, the selected events followed by the remaining events form a legal execution. The cut state is reachable; restarting with the remaining events reaches the original final state. Each process's captured events form an actual prefix of its local history, and the assembled local record equals the corresponding component of that reachable cut state. Random generators, scheduled inputs, channels and pending operations must be represented in the global state or event labels.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, 2026-11-30, C17. Explicit finite-trace model authorized on 2026-12-02. https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU

import Definitions.hex_d2.hex_7c.Def_MUT_ConsistentSnapshots

namespace MindUploadingTheory

theorem consistent_cut_realizes_reachable_snapshot
    {E S P L : Type} [PartialOrder E] [DecidableEq E] [DecidableEq P]
    (enabled : S → E → Prop) (step : E → S → S)
    (owner : E → P) (localState : P → S → L) (localStep : E → L → L)
    (hloc : ∀ p e s, localState p (step e s) =
      if owner e = p then localStep e (localState p s) else localState p s)
    (hexchange : MUTIndependentExchange enabled step)
    (s : S) (events : List E) (K : Finset E)
    (hexec : mutSnapshotExecutable enabled step s events)
    (horder : events.Pairwise (fun e f => ¬ f ≤ e))
    (hchain : ∀ e ∈ events, ∀ f ∈ events, owner e = owner f → e ≤ f ∨ f ≤ e)
    (hcut : MUTCutClosed events K) :
    let before := mutCutBefore events K
    let after := mutCutAfter events K
    mutSnapshotExecutable enabled step s (before ++ after) ∧
    mutSnapshotExecutable enabled step s before ∧
    mutSnapshotExecutable enabled step (mutSnapshotRun step s before) after ∧
    mutSnapshotRun step (mutSnapshotRun step s before) after =
      mutSnapshotRun step s events ∧
    (∀ p, ∃ rest, mutProcessEvents owner p events =
      mutProcessEvents owner p before ++ rest) ∧
    (∀ p, localState p (mutSnapshotRun step s before) =
      mutSnapshotRun localStep (localState p s) (mutProcessEvents owner p before)) := by sorry

end MindUploadingTheory
