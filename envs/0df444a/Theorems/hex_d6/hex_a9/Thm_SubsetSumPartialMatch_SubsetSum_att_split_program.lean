-- Prove2me | Theorems.hex_d6.hex_a9.Thm_SubsetSumPartialMatch_SubsetSum_att_split_program
-- name    : SubsetSumPartialMatch.SubsetSum.att_split_program
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:48:40.656803+00:00
-- url     : https://prove2.me/theorems/d6a94e4f-bbbe-4268-9041-7ed8cf4b2cb3
-- title:
--   Computing the split point $\ell$ of a layer for rational $(l,r)$
-- statement:
--   Let $l,r$ be rationals with $l,r\ge 0$ and $l+r\le \tfrac12$. For $n$ divisible by $6$ and a layer $w\le n/6$ with support density $s=3w/n$, the split point of Section 2.2 is the largest even integer
--
--   $$\ell(n,w)\;\le\;\frac n6\Bigl(1+h(s)+s-2(l-r)(1-s)\Bigr),$$
--
--   where $h$ is the binary entropy function.
--
--   The theorem states that one deterministic program computes this number: on input the two words $n, w$ (with $6\mid n$, $0<n$, $w\le n/6$) it outputs the single word $\ell(n,w)$, and its cost on the log-cost RAM is at most $C(n+1)^k$ for constants $C,k$ independent of $n,w$.
--
--   This is what makes the split point usable inside one attempt of the algorithm of Theorem 2.2: since $l,r$ are rational, comparing the right-hand side with an integer reduces to comparing integer powers $G^Q$ and $2^P$ with $G=n^n/\bigl((3w)^{3w}(n-3w)^{n-3w}\bigr)$, all of polynomially many bits.
--
--   **Formalization Note** The output is `splitPoint n l r (density n w)` with the rationals cast to reals; the RAM is the log-cost RAM of the mission.
-- source:
--   B. Li, L. Ye, Subset Sum via Partial Match, STOC 2027 submission #24, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/24.pdf, proof of Theorem 2.2, p. 12 (definition of the split point ℓ as the largest even integer ≤ (n/6)(1+h(s)+s−2(l−r)(1−s))).

import Mathlib
import Definitions.hex_73.hex_93.Def_SubsetSumPartialMatch_SubsetSum_Reduction
namespace SubsetSumPartialMatch.SubsetSum

/-- Computing the split point of Section 2.2 (p. 12): for rational `l, r ≥ 0` with
`l + r ≤ 1/2`, one deterministic program reads `n` and `w` (with `6 ∣ n`, `0 < n`, `w ≤ n/6`) and
outputs `ℓ = splitPoint n l r (3w/n)`, the largest even integer not greater than
`(n/6)(1 + h(s) + s - 2(l - r)(1 - s))`, `s = 3w/n`, in time polynomial in `n`. -/
theorem att_split_program (l r : ℚ) (hl : 0 ≤ l) (hr : 0 ≤ r) (hlr : l + r ≤ 1 / 2) :
    ∃ P : Program, Deterministic P ∧ ∃ (C : ℝ) (k : ℕ),
      ∀ n w : ℕ, 6 ∣ n → 0 < n → w ≤ n / 6 →
        Outputs P blankTape [(n : ℤ), (w : ℤ)]
            [((splitPoint n (l : ℝ) (r : ℝ) (density n w) : ℕ) : ℤ)] ∧
          CostWithin P blankTape [(n : ℤ), (w : ℤ)] (C * ((n : ℝ) + 1) ^ k) := by sorry

end SubsetSumPartialMatch.SubsetSum
