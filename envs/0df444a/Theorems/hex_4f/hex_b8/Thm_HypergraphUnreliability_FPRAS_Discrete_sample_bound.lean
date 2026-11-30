-- Prove2me | Theorems.hex_4f.hex_b8.Thm_HypergraphUnreliability_FPRAS_Discrete_sample_bound
-- name    : HypergraphUnreliability.FPRAS.Discrete.sample_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T17:00:07.158772+00:00
-- url     : https://prove2.me/theorems/4fb85216-f62f-455f-9064-caaefb4ba64e
-- title:
--   Every discrete sample is at most $2\binom n2u_H(p')$
-- statement:
--   Let $x$ be a valid input of Theorem 1.1. For every bit stream $\omega$ and offset $\mathrm{off}$, the sample $Y$ of the discrete protected-pair sampler satisfies
--   $$0\ \le\ Y(\omega,\mathrm{off})\ \le\ 2\binom n2\,u_H(p'),$$
--   where $p'_e=y_e^{2L}$ are the comparison failure probabilities.
--
--   This is the discrete form of the pointwise bound of Theorem 5.2 / Proposition 6.2. In a step where the state does not change, Lemma 4.1 shows that the killing copies multiply the weight by at most the $p'$-weight of two cuts, at most $(u_H(p'))^{1/L}$. There are at most $n-2$ other steps. Since $u_H(p')$ is at least the product of $p'_e$ over the edges of any cut, which is at least $2^{-O(\beta)}$ when it is positive, the choice $L=n\beta+n$ makes the loss from those steps a factor of at most $2$.
-- source:
--   Zheng, A Fully Polynomial Randomized Approximation Scheme for Hypergraph Unreliability, STOC 2027 submission #37, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/37.pdf, Lemma 4.1 (p. 5), Theorem 5.2 (p. 7), Proposition 6.2; here for the discrete sampler.

import Mathlib
import Definitions.hex_91.hex_d9.Def_HypergraphUnreliability_FPRAS_DiscreteSampler

noncomputable section

open scoped BigOperators Classical

namespace HypergraphUnreliability.FPRAS

theorem Discrete.sample_bound (x : RawInstance) (hx : x.Valid) (ω : ℕ → Bool) (off : ℕ) :
    0 ≤ Discrete.sampleValue x ω off ∧
      ((Discrete.sampleValue x ω off : ℚ) : ℝ) ≤ 2 * (Discrete.N x : ℝ) * Discrete.compTarget x := by sorry

end HypergraphUnreliability.FPRAS
