-- Prove2me | Theorems.hex_9b.hex_da.Thm_RandAKR_lemma_12
-- name    : RandAKR.lemma_12
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T08:22:19.15705+00:00
-- url     : https://prove2.me/theorems/9bda478a-65d8-5cd3-a644-cbcc309706e7
-- title:
--   Lemma 12 — blocks before the final run send $\Omega(n)$ edges to $W$
-- statement:
--   Throughout, $f$ is a nontrivial increasing property of graphs on $n$ vertices, invariant under relabelling, $T=R_{1/3}(f)$ is its bounded-error randomized query complexity, $f^*(G)=1-f(\overline G)$ is its dual, and $d=\lceil\sqrt n\rceil$. The two *signs* are $f$ and $f^*$.
--
--   **The chain.** Start with all $n$ vertices. While fewer than $n/2$ vertices have been detached, look at the current ordinary restriction, with $N$ free vertices. Take its strong sign (the one accepting both $K_{\lfloor N/2\rfloor}\sqcup K_{\lceil N/2\rceil}$ and its complement) and the least $a\in[d,\lfloor N/2\rfloor]$ such that this sign accepts $K_a\sqcup K_{N-a}$. Detach a block of $a$ vertices: on that sign it becomes a clique with no edges to later vertices, and on the opposite sign an independent set joined to all later vertices. Call the terminal vertex set $W$.
--
--   A *run* is a maximal consecutive sequence of blocks detached on the same sign. For each sign $s$, $M_s$ is a minterm (inclusion-minimal positive input) of that sign contained in the positive completion obtained by filling $W$.
--
--   There are $c>0$, $\delta>0$ and $n_0$ such that, whenever $n\ge n_0$ and $T\le\delta n^{3/2}$, the following holds in every chain. If the block $D$ was detached on the sign $\sigma$ and does not belong to the final run, then the fixed minterm of the opposite sign $\bar\sigma$ satisfies
--   $$\#\{\text{edges of }M_{\bar\sigma}\text{ between }D\text{ and }W\}\ \ge\ c\,n .$$
--
--   Distinct blocks use distinct edges, so only $O(T/n)$ blocks precede the final run.
--
--   **Formalization Note** A block precedes the final run exactly when some later block has the other sign. The statement holds for every admissible choice of the minterm $M_{\bar\sigma}$. As in the paper, this is a step of a proof by contradiction: Theorem 1 implies that for small $\delta$ and large $n$ no such $f$ exists.
-- source:
--   X. Sun, C. Wang, An Omega(n^(3/2)) Randomized Query Lower Bound for Monotone Graph Properties, arXiv:2612.06110v2, https://arxiv.org/abs/2612.06110v2, p. 7, Lemma 12

import Mathlib
import Definitions.hex_1e.hex_78.Def_RandAKR_CliqueChain

namespace RandAKR
theorem lemma_12 :
    ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ f : SimpleGraph (Fin n) → Bool, IsLowCost δ f →
      ∀ C : CliqueSeq n, C.IsChain f →
      ∀ i : Fin C.m, C.BeforeFinalRun i →
      ∀ M : SimpleGraph (Fin n), C.IsFixedMinterm f (!C.sign i) M →
        c * n ≤
          {e | e ∈ M.edgeSet ∧ ∃ u ∈ C.block i, ∃ w ∈ C.terminal, e = s(u, w)}.ncard := by sorry
end RandAKR
