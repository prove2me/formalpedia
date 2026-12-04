-- Prove2me | Theorems.hex_a9.hex_fe.Thm_FixedMachinePrec_birth_group_suffix_injection
-- name    : FixedMachinePrec.birth_group_suffix_injection
-- status  : Proved
-- author  : @kj
-- created : 2026-12-03T15:28:05.853427+00:00
-- url     : https://prove2.me/theorems/a9feb3e8-2fb0-5768-a977-ad2c29a94069
-- title:
--   Suffix carrying and the concrete injection define a birth-group update
-- statement:
--   Let $p$ be transitive, let $V\subseteq W$, and let an ordered list of global upward-closed birth groups have the form $(\text{front},B,\text{tail})$. Replace the first retained group $B$ by an upward-closed subset $B'\subseteq B$, discard the earlier groups, append the injection
--
--   $$D_a\setminus P_b,$$
--
--   and prune groups that miss $V$. If every old group restricted to $W$ lies in $P_b$, this operation is a valid carry step in the birth-group update system. A partially retained first group allows a suffix to start inside a switch group.
--
--   For any rank that strictly increases along precedence and any threshold $h$, the set $B\cap\{x:\operatorname{rank}(x)\ge h\}$ is upward closed, so it is an admissible first-group restriction. The conclusion supplies the concrete suffix-carry and cone-injection bridge to the finite-update group bound.
-- source:
--   Klaus Jansen, Precedence Constraint Scheduling with Unit-Time Jobs on a Fixed Number of Machines, revised manuscript Precedence_Lean_1511.tex, Section 7.4 (birth groups and carry/pruning), and Section 7, lemma str:groups (A spare endpoint and at most m entries), paragraphs Disjointness of different birth groups on current nodes and Charging at a strict-step child. Auxiliary formalization of this proof, not a separately numbered theorem.

import Definitions.hex_5d.hex_c4.Def_FixedMachinePrec_BirthGroups
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula

namespace FixedMachinePrec

theorem birth_group_suffix_injection {N : ℕ} (p : Fin N → Fin N → Prop) [DecidableRel p]
    (trans : ∀ x y z, p x y → p y z → p x z)
    (W V left right : Finset (Fin N)) (front tail : List (Finset (Fin N)))
    (head part : Finset (Fin N)) (inside : V ⊆ W)
    (subset : part ⊆ head) (partUp : BirthGroupUpset p part)
    (ups : ∀ B ∈ front ++ head :: tail, BirthGroupUpset p B)
    (cover : ∀ B ∈ front ++ head :: tail, B ∩ W ⊆ predCone p right) :
    BirthGroupStep p (W, front ++ head :: tail)
      (V, pruneBirthGroups V (part :: tail ++ [succCone p left \ predCone p right])) ∧
    ∀ (rank : Fin N → ℕ) (h : ℕ),
      (∀ x y, p x y → rank x < rank y) →
      BirthGroupUpset p (head ∩ Atom.rankSuffixSet rank h) := by sorry

end FixedMachinePrec
