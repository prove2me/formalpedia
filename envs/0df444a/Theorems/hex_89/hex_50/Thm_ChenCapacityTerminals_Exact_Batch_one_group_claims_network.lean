-- Prove2me | Theorems.hex_89.hex_50.Thm_ChenCapacityTerminals_Exact_Batch_one_group_claims_network
-- name    : ChenCapacityTerminals.Exact.Batch.one_group_claims_network
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:24:34.310324+00:00
-- url     : https://prove2.me/theorems/8950363b-3046-5442-8aa7-8caa63e0a71e
-- title:
--   Lemma 3.1 parts 1–2 and Eq. (4) on mission networks: a minimizer $B$ certifies $J\setminus B$ and contains sides for $J\cap B$
-- statement:
--   This is Lemma 3.1 ("One group of terminals, following [Qua26]"), parts 1 and 2, together with equation (4), on the mission's networks.
--
--   Let $D$ be a valid directed network on the vertex set $V$ with root $q$, let $J$ be a group of terminals, and let $U\ge0$. Write $f_D(X)$ for the capacity entering $X$. Let $B\subseteq V\setminus\{q\}$ minimize
--   $$f_D(X)-U\,|J\cap X|$$
--   over all sets $X\subseteq V\setminus\{q\}$. Then:
--   1. **Equation (4).** For every set $S\subseteq V\setminus\{q\}$,
--   $$f_D(S)-f_D(S\cap B)\ \ge\ U\,|J\cap(S\setminus B)| ;$$
--   2. **Part 1.** Every $t\in J\setminus B$ has $q$-to-$t$ minimum-cut value at least $U$: every $q$-to-$t$ sink side $S$ has $f_D(S)\ge U$;
--   3. **Part 2.** Every $t\in J\cap B$ has a minimum $q$-to-$t$ sink side contained in $B$: for every $q$-to-$t$ sink side $S$, the set $S\cap B$ is again a $q$-to-$t$ sink side with $f_D(S\cap B)\le f_D(S)$.
--
--   The proof uses the paper's argument: comparison of $B$ with $B\cup S$, and submodularity of the directed entering-cut function, "as can also be checked on each arc".
--
--   **Formalization Note.** $f_D$ is the mission's `cut`, and sink sides are `PairSide`. Arc records may be parallel.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 3, Lemma 3.1 parts 1-2 and its proof, including equation (4) and 'The directed entering-cut function is submodular, as can also be checked on each arc'.

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Batch

theorem one_group_claims_network (G : Network) (hV : G.Valid) (q : ℕ) (J B : Finset ℕ) (U : ℝ) (hU : 0 ≤ U)
    (hBV : B ⊆ G.vertices \ {q})
    -- B minimizes f(X) - U |J ∩ X| over all sets of nonroots
    (hB : ∀ X ⊆ G.vertices \ {q}, cut G B - U * (J ∩ B).card ≤ cut G X - U * (J ∩ X).card) :
    -- equation (4): every rooted set S pays U for each terminal it adds outside B
    (∀ S ⊆ G.vertices \ {q}, U * (J ∩ (S \ B)).card ≤ cut G S - cut G (S ∩ B)) ∧
    -- part 1: every t ∈ J \ B has q-to-t minimum-cut value at least U
    (∀ t ∈ J, t ∉ B → ∀ S, PairSide G q t S → U ≤ cut G S) ∧
    -- part 2: every t ∈ J ∩ B has a minimum q-to-t sink side contained in B
    (∀ t ∈ J, t ∈ B → ∀ S, PairSide G q t S →
      PairSide G q t (S ∩ B) ∧ S ∩ B ⊆ B ∧ cut G (S ∩ B) ≤ cut G S) := by sorry

end ChenCapacityTerminals.Exact.Batch
