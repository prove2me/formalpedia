-- Prove2me | Theorems.hex_ae.hex_65.Thm_RandRegSparse_theorem_4_3_a
-- name    : RandRegSparse.theorem_4_3_a
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:43:11.138749+00:00
-- url     : https://prove2.me/theorems/ae65134d-fa28-5b90-bb87-5aaf9f1af06f
-- title:
--   Theorem 4.3(a) — random regular graphs reach $\epsilon$-fractional loss at the optimal degree
-- statement:
--   This is part (a) (the $\epsilon$-fractional-loss regime) of Theorem 4.3.
--
--   Fix $p\in(0,1)$ and write $q=1-p$. Each of the $n$ nodes of a graph $G$ on $[n]$ survives independently with probability $p$; $L(G)=2\,[\mathbb M(K_n)-\mathbb M(G)]$ is the matching loss of $G$, where $\mathbb M(H)$ is the expected size of a maximum matching of the subgraph of $H$ induced by the surviving nodes. Let $G\sim\mathcal G(n,d)$ be the random $d$-regular (multi)graph of the configuration model, with loops and multiple edges removed.
--
--   There are constants $\epsilon_0,c>0$ such that for every $0<\epsilon<\epsilon_0$ and every integer
--
--   $$
--   d\ \ge\ \frac{\log(1/\epsilon)+c\,\epsilon\log^2(1/\epsilon)}{\log(1/q)},
--   $$
--
--   the random $d$-regular graph satisfies
--
--   $$
--   \lim_{n\to\infty}\mathbb P_G\{L(G)\le \epsilon n\}=1 .
--   $$
--
--   The degree requirement matches the lower bound $\log(1/\epsilon)/\log(1/q)$ of Theorem 4.1 up to a lower-order term.
--
--   **Formalization Note.** $\mathcal G(n,d)$ is the uniform pairing `AFIsingKS.Matching n d` under `cmProb`; it exists only for $nd$ even, so the limit ranges over $n$ with $nd$ even. Since probabilities are at most $1$, $\lim P=1$ is stated as: for every $\theta>0$ there is $N$ with $P\ge1-\theta$ for all $n\ge N$.
-- source:
--   Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network Designs (EC 2026), arXiv:2606.14995v2, https://arxiv.org/abs/2606.14995, p. 16, Theorem 4.3(a), eq. (4.1)

import Mathlib
import Definitions.hex_08.hex_6b.Def_RandRegSparse_Transport

namespace RandRegSparse

/-- **Theorem 4.3(a)** (Li, Niu, Wei and Xu, arXiv:2606.14995v2, Theorem 4.3(a), p. 16). -/
theorem theorem_4_3_a (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ d : ℕ,
      (Real.log (1 / ε) + c * ε * Real.log (1 / ε) ^ 2) / Real.log (1 / (1 - p)) ≤ (d : ℝ) →
      ∀ θ : ℝ, 0 < θ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even (n * d) →
        1 - θ ≤ AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d =>
          SparseMatchingDesign.matchingLoss p ⊤ (AFIsingKS.toGraph M) ≤ ε * n) := by sorry

end RandRegSparse
