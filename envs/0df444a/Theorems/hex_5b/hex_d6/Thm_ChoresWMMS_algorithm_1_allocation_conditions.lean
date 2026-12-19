-- Prove2me | Theorems.hex_5b.hex_d6.Thm_ChoresWMMS_algorithm_1_allocation_conditions
-- name    : ChoresWMMS.algorithm_1_allocation_conditions
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:14:50.756254+00:00
-- url     : https://prove2.me/theorems/5bd6b9ee-f4ac-53b7-bf14-81e41142ae08
-- title:
--   Algorithm 1: $a$ receives $e_h$ only if $v_a(e_h)\le w_a$ and $v_a(A^{h-1}_a)<3w_a$; $N_h\ne\emptyset$ forces allocation
-- statement:
--   This records the allocation rule of Algorithm 1 (p. 9), as used in the first sentence of the proof of Claim 2: "By construction, $a_{i,j}$ obtains $o_h$ only if $v_{i,j}(o_h)\le w_i$ and the cost of its previously allocated items is less than $3w_i$."
--
--   Consider any run of Algorithm 1, with any tie-breaking. Let $N_h=\{a : v_a(A^{h-1}_a)<3w_a,\ v_a(e_h)\le w_a\}$ be the set of active agents in round $h$. Then:
--
--   1. if item $e_h$ is given to agent $a$, then
--   $$
--   v_a(e_h)\le w_a,\qquad v_a(A^{h-1}_a)<3w_a,
--   $$
--   and $v_a(e_h)\le v_b(e_h)$ for every active agent $b\in N_h$;
--   2. if $e_h$ stays unallocated, then $N_h=\emptyset$;
--   3. if $N_h\neq\emptyset$, then $e_h$ is allocated.
--
--   Item 3 is why Lemma 1, which says that $N_h\neq\emptyset$ in every round, implies that Algorithm 1 allocates every item.
--
--   **Formalization Note** The run is `own : Fin m → Option (Fin n)` satisfying `IsAlgorithm1Run`; `own e = some a` means $e$ went to $a$. $A^{h-1}_a$ is `bundleAfter own e.val a` for $e=e_h$, and $N_h$ is `activeSet I own e`.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Algorithm 1 (p. 9) and proof of Claim 2 (p. 9): 'By construction, a_{i,j} obtains o_h only if v_{i,j}(o_h) <= w_i and the cost of its previously allocated items is less than 3w_i.'; p. 9: 'we only need to prove that in every round of the algorithm, there is at least one active agent, i.e., N_h != emptyset.'

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

open Finset

theorem algorithm_1_allocation_conditions {n m : ℕ} (I : Instance (Fin n) (Fin m))
    (own : Fin m → Option (Fin n)) (hrun : IsAlgorithm1Run I own) :
    (∀ (e : Fin m) (a : Fin n), own e = some a →
      I.v a e ≤ I.w a ∧ I.cost a (bundleAfter own e.val a) < 3 * I.w a ∧
      (∀ b ∈ activeSet I own e, I.v a e ≤ I.v b e)) ∧
    (∀ e : Fin m, own e = none → activeSet I own e = ∅) ∧
    (∀ e : Fin m, (activeSet I own e).Nonempty → ∃ a, own e = some a) := by sorry

end ChoresWMMS
