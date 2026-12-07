-- Prove2me | Theorems.hex_a8.hex_91.Thm_MindUpload_SplitCut_exactJointHoldoutCut
-- name    : MindUpload.SplitCut.exactJointHoldoutCut
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-06T17:03:21.876312+00:00
-- url     : https://prove2.me/theorems/a891aaff-9e55-511a-a564-86a793242806
-- title:
--   Exact discard-budget criterion for holding out both participants and tasks
-- statement:
--   NeuroCore separates previously unseen participants and discusses evaluating unseen tasks. Consider a synthetic design for a split that must hold out *both* axes. Each EEG window has one participant ID and one task ID. Make a bipartite multigraph whose vertices are the two kinds of IDs and whose edges are the individual windows. Parallel edges are allowed. Each edge has a nonnegative integer disposal cost, and some windows are locked and cannot be discarded. Separately specified sets of vertex IDs are required to go to training and to test, respectively; other vertex IDs can be assigned freely.
--
--   A design assigns each vertex to training or test, keeps each locked window, and pays the sum of the costs of all windows joining opposite sides. Within each side the retained windows can then share IDs only with windows assigned to the same side. Prove that a design of cost at most $B$ exists exactly when some set of unlocked windows of total cost at most $B$ can be removed so that no undirected path connects a prescribed training vertex to a prescribed test vertex. Include a path of length zero, so a vertex prescribed to both sides makes the design impossible.
--
--   The problem concerns the amount of metadata-consistent data that may need to be set aside, not the number of correctly predicted labels. It assumes each file row has exactly these IDs; it does not address label balance, unrecorded dependencies, or retention quotas.
-- source:
--   https://mind-upload.com/projects/neurocore/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Relation
open scoped BigOperators

namespace MindUpload.SplitCut

theorem exactJointHoldoutCut (np nt nw B : ℕ)
    (person : Fin nw → Fin np) (task : Fin nw → Fin nt)
    (cost : Fin nw → ℕ) (locked : Finset (Fin nw))
    (train test : Set (Fin np ⊕ Fin nt)) :
    let l : Fin nw → Fin np ⊕ Fin nt := fun w => Sum.inl (person w)
    let r : Fin nw → Fin np ⊕ Fin nt := fun w => Sum.inr (task w)
    let edges : Finset (Fin nw) → (Fin np ⊕ Fin nt) → (Fin np ⊕ Fin nt) → Prop :=
      fun D u v => ∃ w, w ∉ D ∧ ((u = l w ∧ v = r w) ∨ (u = r w ∧ v = l w))
    (∃ side : (Fin np ⊕ Fin nt) → Bool,
      (∀ u ∈ train, side u = true) ∧ (∀ v ∈ test, side v = false) ∧
      (∀ w ∈ locked, side (l w) = side (r w)) ∧
      (∑ w ∈ Finset.univ.filter (fun w => side (l w) ≠ side (r w)), cost w) ≤ B) ↔
    (∃ D : Finset (Fin nw), Disjoint locked D ∧ (∑ w ∈ D, cost w) ≤ B ∧
      ¬ ∃ u ∈ train, ∃ v ∈ test, Relation.ReflTransGen (edges D) u v) := by sorry

end MindUpload.SplitCut
