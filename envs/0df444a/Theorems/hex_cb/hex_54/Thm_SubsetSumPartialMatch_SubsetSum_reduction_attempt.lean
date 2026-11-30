-- Prove2me | Theorems.hex_cb.hex_54.Thm_SubsetSumPartialMatch_SubsetSum_reduction_attempt
-- name    : SubsetSumPartialMatch.SubsetSum.reduction_attempt
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T17:54:39.069232+00:00
-- url     : https://prove2.me/theorems/cb540e25-8565-5ca7-b1d8-7051c72ddc98
-- title:
--   Theorem 2.2, one attempt: a deterministic program on a layer and a hash
-- statement:
--   This is one attempt of the randomized phase of the algorithm of Theorem 2.2, written as a deterministic program whose randomness $(\alpha,\beta)$ is part of its input.
--
--   Let $l,r,\xi,\varepsilon$ be rational with $(l,r)$ an admissible exponent pair, $\xi>0$, $\varepsilon>0$ and $l+r\le\tfrac12-2\xi$. Write $n'=6\lceil n/6\rceil$, let $(z',\tau)$ be the instance padded with zeros, and let $p=2^u$ be its hash modulus. There are a deterministic program and a threshold $N_0$ such that, for an input consisting of an instance $(z,\tau)$, a layer $w\le n'/6$ (support density $s=3w/n'$) and a hash $(\alpha,\beta)\in[0,p)^2$:
--   1. the program outputs *no solution* or a valid witness of $(z,\tau)$;
--   2. for every input-length envelope $B$ of size $2^{o(n)}$, on large instances of input length at most $B(n)$ that are in the many-distinct-sums case $N_{\mathrm{sum}}>2^{(1-2\xi/3)n'/3}$, every attempt uses
--   $$O\bigl(2^{(1/2-\xi/9+\varepsilon)n}\bigr)$$
--   bit operations, uniformly in $w,\alpha,\beta$;
--   3. for every $n\ge N_0$ and every instance with a solution there is a layer $w\le n'/6$ such that, for $(\alpha,\beta)$ uniform in $[0,p)^2$,
--   $$\Pr[\text{the attempt outputs no solution}]\le1-\frac1{2n}.$$
--
--   In the source an attempt hashes the conceptual lists with $h_{\alpha,\beta}$, generates the surviving records, tests them with the half-stars partial match algorithm, and is aborted when it exceeds a budget fixed in advance; the good layer comes from Lemma 2.5 and the survival bound from Lemma 2.6. Repeating $n^2$ independent attempts per layer makes the failure probability $e^{-n/2}$ small.
-- source:
--   B. Li, L. Ye, Subset Sum via Partial Match, STOC 2027 submission #24, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/24.pdf, proof of Theorem 2.2, pp. 11–14: representation and layers (p. 11), split point ℓ (p. 12), filtering by h_{α,β} (p. 13, Lemma 2.6), generation of surviving records (Lemma 2.7), recovery by partial match (Lemma 2.8), and 'Putting things together' (p. 14: an attempt in layer s draws h, aborts after a precomputed budget by Markov's inequality, and succeeds with probability ≥ 1/(n/3+3) - 1/n^2 ≥ 1/(2n)).

import Mathlib
import Definitions.hex_28.hex_c1.Def_SubsetSumPartialMatch_SubsetSum_Thm22Iface
import Definitions.hex_5f.hex_b6.Def_SubsetSumPartialMatch_SubsetSum_PartialMatch

namespace SubsetSumPartialMatch.SubsetSum

/-- One attempt of the algorithm of Theorem 2.2 (pp. 11–14), as a deterministic program run on
the instance, a layer `w ≤ n'/6` and a hash `(α, β) ∈ [0, 2^u)²` (`2^u` the hash modulus of the
padded instance). For rational parameters with `(l, r)` admissible, `ξ > 0`,
`l + r ≤ 1/2 - 2ξ`, `ε > 0`:
1. every such attempt outputs `no solution` or a valid witness;
2. for every input-length envelope, in the many-sums case every attempt costs
   `O(2^{(1/2-ξ/9+ε)n})` (attempts exceeding a computable budget are aborted);
3. for all large `n`, on every yes-instance some layer `w` has failure probability at most
   `1 - 1/(2n)` over a uniform hash. -/
theorem reduction_attempt (l r ξ ε : ℚ) (hadm : AdmissiblePair (l : ℝ) (r : ℝ)) (hξ : 0 < ξ)
    (hlr : l + r ≤ 1 / 2 - 2 * ξ) (hε : 0 < ε) :
    ∃ P : Program, Deterministic P ∧ ∃ N₀ : ℕ,
      (∀ (n : ℕ) (z : Fin n → ℤ) (τ : ℤ) (w α β : ℕ), w ≤ padLen n / 6 →
        α < 2 ^ hashBits z τ → β < 2 ^ hashBits z τ →
        Outputs P blankTape (attWords z τ w α β) noSolutionWords ∨
          ∃ c, IsSolution z τ c ∧ Outputs P blankTape (attWords z τ w α β) (solutionWords c)) ∧
      (∀ B : ℕ → ℕ, IsSubexpEnvelope B → ∃ (C : ℝ) (N : ℕ), 0 < C ∧
        ∀ n ≥ N, ∀ (z : Fin n → ℤ) (τ : ℤ), instanceBits z τ ≤ B n → ManySums (ξ : ℝ) z →
          ∀ w ≤ padLen n / 6, ∀ α < 2 ^ hashBits z τ, ∀ β < 2 ^ hashBits z τ,
            CostWithin P blankTape (attWords z τ w α β)
              (C * (2 : ℝ) ^ ((1 / 2 - (ξ : ℝ) / 9 + (ε : ℝ)) * n))) ∧
      (∀ n ≥ N₀, ∀ (z : Fin n → ℤ) (τ : ℤ), (∃ c, IsSolution z τ c) →
        ∃ w ≤ padLen n / 6,
          hashProb (2 ^ hashBits z τ)
              (fun α β => Outputs P blankTape (attWords z τ w α β) noSolutionWords) ≤
            1 - 1 / (2 * (n : ℝ))) := by sorry

end SubsetSumPartialMatch.SubsetSum
