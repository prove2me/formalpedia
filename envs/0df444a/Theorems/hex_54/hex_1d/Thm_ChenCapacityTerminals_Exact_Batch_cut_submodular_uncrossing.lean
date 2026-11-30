-- Prove2me | Theorems.hex_54.hex_1d.Thm_ChenCapacityTerminals_Exact_Batch_cut_submodular_uncrossing
-- name    : ChenCapacityTerminals.Exact.Batch.cut_submodular_uncrossing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:33:08.451969+00:00
-- url     : https://prove2.me/theorems/541dd261-f995-5eed-8c3c-b5335332d754
-- title:
--   Entering cuts are submodular; minimum rooted and $r$-$t$ sides are closed under $\cap$ and $\cup$
-- statement:
--   This is the submodularity step in the proof of Lemma 3.1 of the source, on the mission's networks: "The directed entering-cut function is submodular, as can also be checked on each arc." It is stated together with the uncrossing consequences that the proof and Quanrud's deterministic uncrossing use: "For a minimum $q$-to-$t$ side $S$ with $t\in B$, $S\cap B$ still contains $t$ and is no more expensive."
--
--   Let $G$ be a valid directed network with nonnegative capacities on $V$, let $r$ be a root, and let $f$ be the entering-cut function. Then:
--   1. for all vertex sets $S,B$,
--   $$
--   f(S\cup B)+f(S\cap B)\ \le\ f(S)+f(B);
--   $$
--   2. if $S$ and $B$ are both rooted minimum sink sides and $S\cap B\neq\emptyset$, then $S\cap B$ and $S\cup B$ are rooted minimum sink sides as well;
--   3. for every vertex $t$, if $S$ and $B$ are both minimum $r$-$t$ sink sides, then so are $S\cap B$ and $S\cup B$.
--
--   **Formalization Note.** $f$ is the mission's `cut`, and optimality is `OptimalRoot` and `OptimalPair`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 3, proof of Lemma 3.1: 'The directed entering-cut function is submodular, as can also be checked on each arc' and 'For a minimum q-to-t side S with t in B, S cap B still contains t and is no more expensive.'

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Batch

theorem cut_submodular_uncrossing (G : Network) (hV : G.Valid) (r : ℕ) :
    -- the entering-cut function is submodular ...
    (∀ S B : Finset ℕ, cut G (S ∪ B) + cut G (S ∩ B) ≤ cut G S + cut G B) ∧
    -- ... so intersecting rooted optima are closed under ∩ and ∪ ...
    (∀ S B : Finset ℕ, OptimalRoot G r S → OptimalRoot G r B → (S ∩ B).Nonempty →
      OptimalRoot G r (S ∩ B) ∧ OptimalRoot G r (S ∪ B)) ∧
    -- ... and minimum r-t sink sides are closed under ∩ and ∪
    (∀ (t : ℕ) (S B : Finset ℕ), OptimalPair G r t S → OptimalPair G r t B →
      OptimalPair G r t (S ∩ B) ∧ OptimalPair G r t (S ∪ B)) := by sorry

end ChenCapacityTerminals.Exact.Batch
