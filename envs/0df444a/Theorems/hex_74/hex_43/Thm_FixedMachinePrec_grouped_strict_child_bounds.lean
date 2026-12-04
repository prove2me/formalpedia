-- Prove2me | Theorems.hex_74.hex_43.Thm_FixedMachinePrec_grouped_strict_child_bounds
-- name    : FixedMachinePrec.grouped_strict_child_bounds
-- status  : Proved
-- author  : @kj
-- created : 2026-12-04T12:25:56.764481+00:00
-- url     : https://prove2.me/theorems/744364cd-ace0-571c-85b1-9c52ee5d8a57
-- title:
--   One birth-group path gives both the m-1 group bound and the m-entry bound
-- statement:
--   Start with a single root entry and follow a finite nested-domain path of grouped birth updates. A switch creates one group with at most two entries. A carry retains subsets of old groups without splitting them or increasing their entry counts, appends one singleton injection disjoint from the parent envelope of old qualifiers, and prunes groups missing the child.
--
--   Consider a further carry update from parent $W$ to child $V$. Suppose every retained qualifier in $V$ is high relative to a cutoff $L$, every high child job precedes a job in an $m$-job endpoint slot $Z\subseteq W$, and one endpoint job has no predecessor in $W\setminus L$. For $m\ge1$, the updated groups are pairwise disjoint on the whole parent before pruning, and the pruned list satisfies
--
--   $$\#\text{birth groups}\le m-1,\qquad\#\text{entries}\le m.$$
--
--   Both conclusions use the same path of actual entry blocks. No final shape invariant or final disjointness is assumed. The finite-path hypothesis explicitly records the local qualifier-envelope and upward-closure conditions. Establishing these conditions throughout the full annotated hierarchy remains a separate construction obligation.
-- source:
--   Klaus Jansen, Precedence Constraint Scheduling with Unit-Time Jobs on a Fixed Number of Machines, revised manuscript Precedence_Lean_1511.tex, Section 7.4 (birth groups and carry/pruning), and Section 7, lemma str:groups (A spare endpoint and at most m entries), paragraphs Disjointness of different birth groups on current nodes and Charging at a strict-step child. Auxiliary formalization of this proof, not a separately numbered theorem.

import Definitions.hex_ff.hex_0d.Def_FixedMachinePrec_EntryBirthGroups

namespace FixedMachinePrec

theorem grouped_strict_child_bounds {N : ℕ} (p : Fin N → Fin N → Prop)
    (W₀ J₀ W V L Z P J : Finset (Fin N))
    (rootUp : BirthGroupUpset p J₀)
    (groups retained : List (List (Finset (Fin N))))
    (path : Relation.ReflTransGen (GroupedBirthStep p)
      (W₀,pruneEntryGroups W₀ [[J₀]]) (W,groups))
    (refines : List.Forall₂ (fun B A => B.length ≤ A.length ∧
      entryUnion B ⊆ entryUnion A ∧ BirthGroupUpset p (entryUnion B)) retained groups)
    (inside : V ⊆ W) (cover : ∀ B ∈ groups, entryUnion B ∩ W ⊆ P)
    (fresh : Disjoint J P) (up : BirthGroupUpset p J)
    (m : ℕ) (hm : 1 ≤ m) (domain : Z ⊆ W) (size : Z.card = m)
    (high : ∀ B ∈ retained ++ [[J]], ∀ x ∈ entryUnion B ∩ V, x ∉ L)
    (reach : ∀ x ∈ V \ L, ∃ y ∈ Z, p x y)
    (spare : ∃ e ∈ Z, ∀ x ∈ W \ L, ¬p x e) :
    (retained.map entryUnion ++ [J]).Pairwise (fun A B => Disjoint (A ∩ W) (B ∩ W)) ∧
    (pruneEntryGroups V (retained ++ [[J]])).length ≤ m-1 ∧
    (pruneEntryGroups V (retained ++ [[J]])).flatten.length ≤ m := by sorry

end FixedMachinePrec
