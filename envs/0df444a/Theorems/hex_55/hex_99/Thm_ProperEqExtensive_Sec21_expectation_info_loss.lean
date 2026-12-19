-- Prove2me | Theorems.hex_55.hex_99.Thm_ProperEqExtensive_Sec21_expectation_info_loss
-- name    : ProperEqExtensive.Sec21.expectation_info_loss
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:01:01.497228+00:00
-- url     : https://prove2.me/theorems/55991f97-0de8-56f5-8288-c75968603ffa
-- title:
--   Sequence form: $2^d$ pure strategies, and different distributions with equal expectations
-- statement:
--   Representing mixed strategies of an extensive-form game by their expectations (sequence-form points) is exponentially more concise, and it loses information.
--
--   For every $d\ge2$ there is a tree-form decision problem $T$ (the Bayesian problem whose root has $d$ binary decision points) with $2d+1$ sequences, such that:
--
--   1. $T$ has exactly $2^d$ pure strategies, i.e. the set $S$ of pure sequence-form strategies satisfies $|S|=2^d$, while points of the sequence-form polytope $X$ have only $2d+1$ coordinates;
--   2. there are two **different** probability distributions $\mu_1\ne\mu_2$ on $S$ with the same expectation:
--
--   $$
--   \sum_{s\in S}\mu_1(s)\,s=\sum_{s\in S}\mu_2(s)\,s .
--   $$
--
--   This illustrates Section 2.1 of the source. "Since $S_i$ can be exponentially large, mixed strategies cannot be represented concisely", so the source works with expectations $x=\mathbb E_{s\sim\lambda}s\in X$. Footnote 3 notes that "moving from distributions to their expectations incurs a loss of information: for any given $x$ there may be many distributions $\lambda$ whose expectation is $x$". In the example, $\mu_1$ is uniform on the pure strategies choosing $(0,0)$ and $(1,1)$ at the first two decision points, and $\mu_2$ is uniform on $(0,1)$ and $(1,0)$; all other decision points choose $0$.
--
--   **Formalization Note** Distributions are nonnegative weight functions summing to $1$ over the finite set `T.pure`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2.1, p. 5 (PDF p. 7), paragraph on representing mixed strategies by expectations, and footnote 3.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec21

open ProperEqExtensive

theorem expectation_info_loss (d : ℕ) (hd : 2 ≤ d) :
    ∃ T : TFDP, T.m = 2 * d + 1 ∧ T.pure.card = 2 ^ d ∧
      ∃ μ₁ μ₂ : (Fin T.m → ℝ) → ℝ, (∀ s, 0 ≤ μ₁ s) ∧ (∀ s, 0 ≤ μ₂ s) ∧
        ∑ s ∈ T.pure, μ₁ s = 1 ∧ ∑ s ∈ T.pure, μ₂ s = 1 ∧
        ∑ s ∈ T.pure, μ₁ s • s = ∑ s ∈ T.pure, μ₂ s • s ∧ ∃ s ∈ T.pure, μ₁ s ≠ μ₂ s := by
  sorry

end ProperEqExtensive.Sec21
