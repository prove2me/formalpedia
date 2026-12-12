-- Prove2me | Theorems.hex_6e.hex_4c.Thm_RandAKR_section_5_chain
-- name    : RandAKR.section_5_chain
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T08:21:45.317989+00:00
-- url     : https://prove2.me/theorems/6e4c3bd5-bb46-570e-968b-7e4d1902cee5
-- title:
--   Section 5 — the chain of clique restrictions exists and stays nonconstant
-- statement:
--   Throughout, $f$ is a nontrivial increasing property of graphs on $n$ vertices, invariant under relabelling, $T=R_{1/3}(f)$ is its bounded-error randomized query complexity, $f^*(G)=1-f(\overline G)$ is its dual, and $d=\lceil\sqrt n\rceil$. The two *signs* are $f$ and $f^*$.
--
--   **The chain.** Start with all $n$ vertices. While fewer than $n/2$ vertices have been detached, look at the current ordinary restriction, with $N$ free vertices. Take its strong sign (the one accepting both $K_{\lfloor N/2\rfloor}\sqcup K_{\lceil N/2\rceil}$ and its complement) and the least $a\in[d,\lfloor N/2\rfloor]$ such that this sign accepts $K_a\sqcup K_{N-a}$. Detach a block of $a$ vertices: on that sign it becomes a clique with no edges to later vertices, and on the opposite sign an independent set joined to all later vertices. Call the terminal vertex set $W$.
--
--   There are $\delta>0$ and $n_0$ such that, whenever $n\ge n_0$ and $T\le\delta n^{3/2}$:
--
--   1. the procedure can be carried out, that is, a chain exists;
--   2. in every chain, the restriction after each number $i=0,1,\dots,m$ of detached blocks is a nonconstant ordinary restriction on the remaining vertices;
--   3. in every chain, the terminal set satisfies
--   $$|W|\ \ge\ \frac n4 .$$
--
--   This supports every later use of the chain, in particular the choice of the fixed minterms inside the terminal completion.
--
--   **Formalization Note** The chain is a structure carrying the blocks, their signs and the stopping rule; the statement covers all chains because the procedure leaves the choice of block vertices free. As in the paper, this is a step of a proof by contradiction: Theorem 1 implies that for small $\delta$ and large $n$ no such $f$ exists.
-- source:
--   X. Sun, C. Wang, An Omega(n^(3/2)) Randomized Query Lower Bound for Monotone Graph Properties, arXiv:2612.06110v2, https://arxiv.org/abs/2612.06110v2, p. 7, Section 5, the two paragraphs before the definition of the minterms M_rho

import Mathlib
import Definitions.hex_1e.hex_78.Def_RandAKR_CliqueChain

namespace RandAKR
theorem section_5_chain :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ f : SimpleGraph (Fin n) → Bool, IsLowCost δ f →
      (∃ C : CliqueSeq n, C.IsChain f) ∧
      ∀ C : CliqueSeq n, C.IsChain f →
        (∀ i ≤ C.m, IsOrdinary f (C.restriction i) (C.rem i) ∧
          (C.restriction i).Nonconstant f) ∧
        n ≤ 4 * C.terminal.card := by sorry
end RandAKR
