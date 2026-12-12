-- Prove2me | Theorems.hex_d4.hex_ea.Thm_RandAKR_lemma_11
-- name    : RandAKR.lemma_11
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T08:21:57.426145+00:00
-- url     : https://prove2.me/theorems/d4ea947f-fb18-5dcc-99ce-1f49069f05c6
-- title:
--   Lemma 11 — blocks larger than $d$ occupy $o(n)$ vertices
-- statement:
--   Throughout, $f$ is a nontrivial increasing property of graphs on $n$ vertices, invariant under relabelling, $T=R_{1/3}(f)$ is its bounded-error randomized query complexity, $f^*(G)=1-f(\overline G)$ is its dual, and $d=\lceil\sqrt n\rceil$. The two *signs* are $f$ and $f^*$.
--
--   **The chain.** Start with all $n$ vertices. While fewer than $n/2$ vertices have been detached, look at the current ordinary restriction, with $N$ free vertices. Take its strong sign (the one accepting both $K_{\lfloor N/2\rfloor}\sqcup K_{\lceil N/2\rceil}$ and its complement) and the least $a\in[d,\lfloor N/2\rfloor]$ such that this sign accepts $K_a\sqcup K_{N-a}$. Detach a block of $a$ vertices: on that sign it becomes a clique with no edges to later vertices, and on the opposite sign an independent set joined to all later vertices. Call the terminal vertex set $W$.
--
--   Fix $\varepsilon>0$. There are $\delta>0$ and $n_0$ such that, whenever $n\ge n_0$ and $T\le\delta n^{3/2}$, every chain with blocks $D_1,\dots,D_m$ satisfies
--   $$\sum_{i:\,|D_i|>d}|D_i|\ \le\ \varepsilon n .$$
--
--   All but a small fraction of the detached vertices therefore lie in blocks of size exactly $d$.
--
--   **Formalization Note** The paper's $o(n)$ is stated with explicit constants: $\delta$ and $n_0$ depend only on $\varepsilon$. As in the paper, this is a step of a proof by contradiction: Theorem 1 implies that for small $\delta$ and large $n$ no such $f$ exists.
-- source:
--   X. Sun, C. Wang, An Omega(n^(3/2)) Randomized Query Lower Bound for Monotone Graph Properties, arXiv:2612.06110v2, https://arxiv.org/abs/2612.06110v2, p. 7, Lemma 11

import Mathlib
import Definitions.hex_1e.hex_78.Def_RandAKR_CliqueChain

namespace RandAKR
theorem lemma_11 (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ f : SimpleGraph (Fin n) → Bool, IsLowCost δ f →
      ∀ C : CliqueSeq n, C.IsChain f →
        (∑ i with cutoff n < (C.block i).card, ((C.block i).card : ℝ)) ≤ ε * n := by sorry
end RandAKR
