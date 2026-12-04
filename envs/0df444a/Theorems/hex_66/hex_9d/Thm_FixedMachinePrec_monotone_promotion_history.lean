-- Prove2me | Theorems.hex_66.hex_9d.Thm_FixedMachinePrec_monotone_promotion_history
-- name    : FixedMachinePrec.monotone_promotion_history
-- status  : Proved
-- author  : @kj
-- created : 2026-12-04T14:19:19.70182+00:00
-- url     : https://prove2.me/theorems/669d57bb-a741-50cf-b5f2-c640d942fa42
-- title:
--   Promotion histories retain strictly increasing cutoff labels
-- statement:
--   A finite promotion pass between priority cutoffs can retain endpoint/cutoff pairs whose endpoint positions and cutoff indices are both strictly increasing. Every retained edge is a common-cutoff separator edge with a spare endpoint job and a causal promoted-job witness. Its cutoff lies in the processed range. The final processed prefix is separated at the last retained endpoint. The history may be empty; then the last position is the exterior start. No artificial actual separator is inserted in that case. These labels preserve the chronological cutoff information needed to compare a first causal promotion with later child cutoffs.
-- source:
--   Klaus Jansen, Precedence Constraint Scheduling with Unit-Time Jobs on a Fixed Number of Machines, revised manuscript Precedence_Lean_1511.tex, Section 7.4 (birth groups and carry/pruning), and Section 7, lemma str:groups (A spare endpoint and at most m entries), paragraphs Disjointness of different birth groups on current nodes and Charging at a strict-step child. Auxiliary formalization of this proof, not a separately numbered theorem. Strengthened auxiliary interface for the common-cutoff walk and the past-boundary invariant.

import Mathlib
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator

namespace FixedMachinePrec

theorem monotone_promotion_history {N m : ℕ}
    (p : Fin N → Fin N → Prop) [DecidableRel p] (hp : IsStrictOrder' p)
    (W : Finset (Fin N)) (pri : List (Fin N)) (priority : IsPriorityList p W pri)
    (S : List (Finset (Fin N))) (normalized : IsNormalized p m W pri S)
    (lo hi : ℕ) (order : lo ≤ hi) (bound : hi ≤ W.card) (ext : Finset (Fin N))
    (up : ∀ x ∈ ext, ∀ y ∈ W, p x y → y ∈ ext)
    (start : priorityPrefix pri lo ⊆ ext) :
    let sep := fun k t => if t=0 then priorityPrefix pri k ⊆ ext
      else Separates p S (priorityPrefix pri k) t
    let link := fun a b : ℕ × ℕ => sep b.2 a.1 ∧ sep b.2 b.1 ∧
      (∃ e ∈ S.getD (b.1-1) ∅, ∀ y ∈ W \ priorityPrefix pri b.2, ¬p y e) ∧
      (∃ j ∈ priorityPrefix pri (b.2+1) \ priorityPrefix pri b.2,
        a.1 < localTime S j ∧ localTime S j ≤ b.1 ∧
        j ∉ (if a.1=0 then ext else succCone p (S.getD (a.1-1) ∅)))
    ∃ events : List (ℕ × ℕ), ∃ last : ℕ × ℕ,
      ((0,lo)::events).Pairwise (fun a b => a.1 < b.1) ∧
      events.Pairwise (fun a b => a.2 < b.2) ∧
      ((0,lo)::events).IsChain link ∧
      (∀ e ∈ events, lo ≤ e.2 ∧ e.2 < hi ∧ 1 ≤ e.1 ∧ e.1 ≤ S.length) ∧
      ((0,lo)::events).getLast? = some last ∧ sep hi last.1 := by sorry

end FixedMachinePrec
