-- Prove2me | Theorems.hex_d0.hex_82.Thm_MindUpload_Distributed_recoverJobAssignment_iff_groupOutageCapacity
-- name    : MindUpload.Distributed.recoverJobAssignment_iff_groupOutageCapacity
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-05T00:33:50.901382+00:00
-- url     : https://prove2.me/theorems/d0827565-6cf3-5342-b621-ac4e0de11102
-- title:
--   When can every job be reassigned after separate worker-group outages?
-- statement:
--   A distributed reproducibility run has a finite set $J$ of jobs and finitely many worker groups $G$. Each slot is identified by its group and local slot name and can run at most one job in the round. For job $j$ and group $g$, let $A_g(j)$ be the finite eligible slot set; it can be empty. An outage may remove any collection $F_g$ of at most $b_g$ slots from each group. Once the outages are known, the scheduler may reassign all jobs to distinct surviving eligible slots. No assignment is required to work unchanged across outages.
--
--   For a subset $S\subseteq J$, write $N_g(S)=\bigcup_{j\in S} A_g(j)$. Prove that a complete reassignment exists after every admissible outage if and only if every subset $S$ satisfies
--   $$
--   |S|\ \le\ \sum_{g\in G}\max\{0,\,|N_g(S)|-b_g\}.
--   $$
--   The formalization uses subtraction truncated at zero. The criterion evaluates separate group limits rather than treating all workers as interchangeable or subtracting a common outage limit from total capacity. It models one round and fixed eligibility; it does not predict outage probabilities, errors in completed results, or completion times.
-- source:
--   https://mind-upload.com/projects/distributed/

import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic

open scoped BigOperators
namespace MindUpload.Distributed

def availableInGroups {J G W : Type*} [Fintype G] [DecidableEq W]
    (eligible : J → G → Finset W) (failed : G → Finset W) (j : J) :
    Finset (Sigma fun _ : G => W) :=
  Finset.univ.sigma (fun g => eligible j g \ failed g)

end MindUpload.Distributed

open scoped BigOperators
namespace MindUpload.Distributed

theorem recoverJobAssignment_iff_groupOutageCapacity
    {J G W : Type*} [Finite J] [Fintype G]
    [DecidableEq J] [DecidableEq G] [DecidableEq W]
    (eligible : J → G → Finset W) (budget : G → ℕ) :
    (∀ failed : G → Finset W, (∀ g, (failed g).card ≤ budget g) →
      ∃ assign : J → Sigma (fun _ : G => W),
        Function.Injective assign ∧ ∀ j, assign j ∈ availableInGroups eligible failed j) ↔
    ∀ S : Finset J, S.card ≤ ∑ g : G, ((S.biUnion (fun j => eligible j g)).card - budget g) := by sorry
end MindUpload.Distributed
