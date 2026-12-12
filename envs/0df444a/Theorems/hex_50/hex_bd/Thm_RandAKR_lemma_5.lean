-- Prove2me | Theorems.hex_50.hex_bd.Thm_RandAKR_lemma_5
-- name    : RandAKR.lemma_5
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T08:19:28.331916+00:00
-- url     : https://prove2.me/theorems/50bdb329-c86f-50b5-aad7-aa6e438d7616
-- title:
--   Lemma 5 — certificate size at most $3t$
-- statement:
--   Let $h:2^\Omega\to\{0,1\}$ be an increasing Boolean function on a finite coordinate set, and suppose $R_{1/3}(h)\le t$.
--
--   1. Let $P$ be a minterm of $h$, that is, an inclusion-minimal set with $h(P)=1$. Every randomized algorithm that computes $h$ with error at most $1/3$ and makes at most $t$ queries satisfies
--   $$\Pr[\text{the algorithm queries }e\text{ on input }P]\ \ge\ \tfrac13\qquad\text{for every }e\in P .$$
--   2. Every minterm $P$ satisfies $|P|\le3t$.
--   3. Every maximal negative input $N$ (an inclusion-maximal set with $h(N)=0$) satisfies $|\Omega\setminus N|\le3t$.
--
--   The lemma converts a query budget into an edge budget for minterms and for complements of maximal negative graphs.
-- source:
--   X. Sun, C. Wang, An Omega(n^(3/2)) Randomized Query Lower Bound for Monotone Graph Properties, arXiv:2612.06110v2, https://arxiv.org/abs/2612.06110v2, p. 4, Lemma 5

import Mathlib
import Definitions.hex_67.hex_22.Def_RandAKR_Query

namespace RandAKR
theorem lemma_5 {Ω : Type} [Finite Ω] (h : Set Ω → Bool) (hmono : Monotone h) (t : ℕ)
    (ht : R h ≤ t) :
    (∀ P : Set Ω, Minimal (fun X => h X = true) P →
      (∀ A : QAlgorithms.RandDecisionTree Ω Bool Bool, ComputesWithin A h t →
        ∀ e ∈ P, 1 / 3 ≤ queryProb A P e) ∧
      P.ncard ≤ 3 * t) ∧
    ∀ N : Set Ω, Maximal (fun X => h X = false) N → Nᶜ.ncard ≤ 3 * t := by sorry
end RandAKR
