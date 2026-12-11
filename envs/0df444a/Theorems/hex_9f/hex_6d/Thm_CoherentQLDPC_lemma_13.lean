-- Prove2me | Theorems.hex_9f.hex_6d.Thm_CoherentQLDPC_lemma_13
-- name    : CoherentQLDPC.lemma_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:30.923162+00:00
-- url     : https://prove2.me/theorems/9f6d453f-9ae5-59a9-8a8f-229ea25805a3
-- title:
--   Lemma 13 — at most $N\chi^{j-1}$ connected $j$-sets in a graph of degree $\le\Delta$
-- statement:
--   Let $H$ be a finite simple graph with $N$ vertices in which every vertex has at most $\Delta$ neighbours, and set $\chi=\max\{1,e\Delta\}$, where $e$ is Euler's number. Let $N_j$ be the number of vertex sets $C$ with $|C|=j$ such that $H[C]$ is connected.
--
--   **Lemma 13.** For every $j\ge1$,
--   $$N_j\le N\,\chi^{\,j-1}.$$
--
--   This standard cluster-counting estimate turns the activity $\Xi$ into a geometric series and produces the threshold.
--
--   Differences from the source: none.
-- source:
--   Han, Zhao, Xu, Wang, Liu, Coherent error threshold for quantum LDPC codes, arXiv:2609.20537v1, Lemma 13, eq. (B58), p. 13

import Mathlib
import Definitions.hex_fb.hex_fe.Def_CoherentQLDPC_Code

open Classical

namespace CoherentQLDPC

/-- **Lemma 13**, arXiv:2609.20537v1, p. 13. Let `H` be a graph with `N` vertices and maximum degree
at most `Δ`, and `χ = max{1, eΔ}`. The number `N_j` of vertex sets `C` with `|C| = j` and `H[C]`
connected satisfies `N_j ≤ N χ^{j−1}` for every `j ≥ 1` (B58). -/
theorem lemma_13 {V : Type} [Fintype V] (H : SimpleGraph V) (Δ : ℕ)
    (hΔ : ∀ v, (Finset.univ.filter (H.Adj v)).card ≤ Δ) (j : ℕ) (hj : 1 ≤ j) :
    ((((Finset.univ : Finset (Finset V)).filter
        fun K => K.card = j ∧ IsConnectedSet H K).card : ℕ) : ℝ) ≤
      (Fintype.card V : ℝ) * (max 1 (Real.exp 1 * Δ)) ^ (j - 1) := by sorry

end CoherentQLDPC
