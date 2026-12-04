-- Prove2me | Theorems.hex_52.hex_22.Thm_FixedMachinePrec_birth_group_update_bound
-- name    : FixedMachinePrec.birth_group_update_bound
-- status  : Proved
-- author  : @kj
-- created : 2026-12-03T15:28:05.739224+00:00
-- url     : https://prove2.me/theorems/5222bfa3-9d63-5354-bf79-8671b073c92f
-- title:
--   Birth-group separation along finite updates and the strict-step group bound
-- statement:
--   Let a finite sequence of nested domains and birth-group lists start with one global upset. Each update either switches to one new upset, or refines the old groups without splitting them, appends an upset disjoint from the parent envelope of old qualifiers, and prunes groups missing the child. Then distinct retained groups are disjoint on the current domain; every group is a global upset and meets that domain.
--
--   For a further carry-and-injection update from a parent $W$ to a child $V$, the updated groups are already disjoint on the whole parent before pruning. Suppose their child jobs are high relative to a cutoff $L$, every high child job precedes a job in an $m$-job endpoint slot $Z\subseteq W$, and one job of $Z$ has no predecessor in $W\setminus L$. Then
--
--   $$\bigl|\operatorname{prune}_V(\text{retained groups followed by the injection})\bigr|\le m-1.$$
--
--   Only disjointness inside the current parent is required. The result isolates the inductive group-separation argument used by the hierarchy construction; it does not assert existence of that construction.
-- source:
--   Klaus Jansen, Precedence Constraint Scheduling with Unit-Time Jobs on a Fixed Number of Machines, revised manuscript Precedence_Lean_1511.tex, Section 7.4 (birth groups and carry/pruning), and Section 7, lemma str:groups (A spare endpoint and at most m entries), paragraphs Disjointness of different birth groups on current nodes and Charging at a strict-step child. Auxiliary formalization of this proof, not a separately numbered theorem.

import Definitions.hex_5d.hex_c4.Def_FixedMachinePrec_BirthGroups

namespace FixedMachinePrec

theorem birth_group_update_bound {N : ℕ} (p : Fin N → Fin N → Prop)
    (W₀ J₀ : Finset (Fin N)) (rootUp : BirthGroupUpset p J₀)
    (W : Finset (Fin N)) (groups : List (Finset (Fin N)))
    (path : Relation.ReflTransGen (BirthGroupStep p)
      (W₀, pruneBirthGroups W₀ [J₀]) (W, groups)) :
    groups.Pairwise (fun A B => Disjoint (A ∩ W) (B ∩ W)) ∧
    (∀ B ∈ groups, BirthGroupUpset p B) ∧
    (∀ B ∈ groups, (B ∩ W).Nonempty) ∧
    ∀ (retained : List (Finset (Fin N))) (P J V L Z : Finset (Fin N)) (m : ℕ),
      BirthGroupRefinement p retained groups →
      (∀ B ∈ groups, B ∩ W ⊆ P) → Disjoint J P → BirthGroupUpset p J →
      V ⊆ W → Z ⊆ W → Z.card = m →
      (∀ B ∈ retained ++ [J], ∀ x ∈ B ∩ V, x ∉ L) →
      (∀ x ∈ V \ L, ∃ y ∈ Z, p x y) →
      (∃ e ∈ Z, ∀ x ∈ W \ L, ¬p x e) →
      (retained ++ [J]).Pairwise (fun A B => Disjoint (A ∩ W) (B ∩ W)) ∧
      (pruneBirthGroups V (retained ++ [J])).length ≤ m-1 := by sorry

end FixedMachinePrec
