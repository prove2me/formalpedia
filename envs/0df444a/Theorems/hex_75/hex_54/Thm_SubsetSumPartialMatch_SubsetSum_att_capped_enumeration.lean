-- Prove2me | Theorems.hex_75.hex_54.Thm_SubsetSumPartialMatch_SubsetSum_att_capped_enumeration
-- name    : SubsetSumPartialMatch.SubsetSum.att_capped_enumeration
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T19:03:19.97134+00:00
-- url     : https://prove2.me/theorems/75549f3d-f661-4eb9-8441-4d71bf94917c
-- title:
--   Lemma 2.7 with abort: capped bucket enumeration of the surviving records
-- statement:
--   Let $l,r\ge 0$ be rationals with $l+r\le\tfrac12$. There is a deterministic program $P$ with the following properties, where for an instance $(z,\tau)$ of length $n$ we write $m=6\lceil n/6\rceil$, $z'$ for $z$ padded with zeros to length $m$, $p,q$ for the hash modulus and window of $(z',\tau)$, $\ell=\ell(m,w)$ for the split point of layer $w$, and $\mathrm{cap}_L,\mathrm{cap}_R$ for the caps $\lfloor 16m^2 2^{m/3+\ell}/2^t\rfloor$ and $\lfloor16m^2\binom{m/3}{w}2^w2^{m-m/3-\ell}/2^t\rfloor$, $t=\lfloor\log_2 N_{\mathrm{sum}}(z')\rfloor$.
--
--   1. On input $(z,\tau,w,\alpha,\beta)$ with $w\le m/6$ and $\alpha,\beta<p$, the program halts with an output that is either the abort word $[-1]$ or the matching input of Lemma 2.8: the instance, $w$, $\ell$, and lists $L_A,L_B$ enumerating (without repetition) the left and right records of layer $w$ of $z'$ that survive $h_{\alpha,\beta}$, with $|L_A|\le\mathrm{cap}_L$ and $|L_B|\le\mathrm{cap}_R$.
--   2. If $n>0$ and the numbers of scanned left and right half-list pairs do not exceed $\mathrm{cap}_L$, $\mathrm{cap}_R$, the program does not abort.
--   3. For every input-length envelope $B$ of size $2^{o(n)}$ there is $g(n)=o(n)$ such that on instances with $L(z,\tau)\le B(n)$ the cost is at most
--
--   $$2^{g(n)}\Bigl(2^{m/3}+|A_1|+|A_2|+|B_1|+|B_2|+\mathrm{cap}_L+\mathrm{cap}_R\Bigr).$$
--
--   This is the record-generation stage of one attempt of Theorem 2.2: the program pairs half-lists through a direct-address table of buckets $\lfloor x/q\rfloor$ and stops as soon as a cap is exceeded, so its cost is bounded uniformly in $(\alpha,\beta)$.
--
--   **Formalization Note** The abort word is `abortWords = [-1]`, the output format is `matchWords`; the $2^{m/3}$ term pays for computing $N_{\mathrm{sum}}$ and the caps.
-- source:
--   B. Li, L. Ye, Subset Sum via Partial Match, STOC 2027 submission #24, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/24.pdf, proof of Lemma 2.7, p. 13 (meet-in-the-middle over half-lists, keys additive over the halves, the interval of αk₁ mod p is a cyclic interval; right side grouped by the number of nonzero prefix entries) and p. 14 (attempts are aborted after a precomputed budget).

import Mathlib
import Definitions.hex_10.hex_33.Def_SubsetSumPartialMatch_SubsetSum_Problem
import Definitions.hex_74.hex_41.Def_SubsetSumPartialMatch_SubsetSum_AttIface
namespace SubsetSumPartialMatch.SubsetSum

/-- The enumeration step of one attempt (Lemma 2.7, p. 13, in bucket form, with the abort of
p. 14). One deterministic program, on input `attWords z τ w α β`, pads the instance to length
`n' = padLen n`, computes `N_sum`, `p`, `q`, `ℓ = attSplit l r n w` and the caps, and lists the
surviving records of layer `w` under `h_{α,β}` by the bucket meet-in-the-middle over the
half-lists, aborting (output `[-1]`) as soon as a scan count exceeds its cap. Otherwise it outputs
`matchWords z' τ w ℓ LA LB` with `LA`, `LB` enumerating the surviving records. It never aborts when
both scan counts are within their caps, and its cost is
`2^{o(n)} (2^{n'/3} + |A₁| + |A₂| + |B₁| + |B₂| + cap_L + cap_R)`, uniformly in `w, α, β`. -/
theorem att_capped_enumeration (l r : ℚ) (hl : 0 ≤ l) (hr : 0 ≤ r) (hlr : l + r ≤ 1 / 2) :
    ∃ P : Program, Deterministic P ∧
      (∀ (n : ℕ) (z : Fin n → ℤ) (τ : ℤ) (w α β : ℕ), w ≤ padLen n / 6 →
        α < hashModulus (padZ z) τ → β < hashModulus (padZ z) τ →
        ∃ out : List ℤ, Outputs P blankTape (attWords z τ w α β) out ∧
          (out = abortWords ∨
            ∃ LA LB : List (Fin (padLen n) → ℤ),
              Enumerates LA (survivingLeft (padZ z) τ (attSplit l r n w) α β) ∧
              Enumerates LB (survivingRight (padZ z) τ (attSplit l r n w) w α β) ∧
              LA.length ≤ capLeft (padLen n) (attSplit l r n w) (Nsum (padZ z)) ∧
              LB.length ≤ capRight (padLen n) (attSplit l r n w) w (Nsum (padZ z)) ∧
              out = matchWords (padZ z) τ w (attSplit l r n w) LA LB) ∧
          (0 < n →
            scanLeft (padZ z) (attSplit l r n w) (hashModulus (padZ z) τ)
                (hashWindow (padZ z) τ) α β ≤
              capLeft (padLen n) (attSplit l r n w) (Nsum (padZ z)) →
            scanRight (padZ z) τ (attSplit l r n w) w (hashModulus (padZ z) τ)
                (hashWindow (padZ z) τ) α β ≤
              capRight (padLen n) (attSplit l r n w) w (Nsum (padZ z)) →
            out ≠ abortWords)) ∧
      ∀ B : ℕ → ℕ, IsSubexpEnvelope B →
        ∃ g : ℕ → ℝ, Asymptotics.IsLittleO Filter.atTop g (fun n : ℕ => (n : ℝ)) ∧
          ∀ (n : ℕ) (z : Fin n → ℤ) (τ : ℤ), instanceBits z τ ≤ B n →
            ∀ w ≤ padLen n / 6, ∀ α < hashModulus (padZ z) τ, ∀ β < hashModulus (padZ z) τ,
              CostWithin P blankTape (attWords z τ w α β)
                ((2 : ℝ) ^ g n *
                  ((2 : ℝ) ^ (padLen n / 3) +
                    (leftHalf1 (padLen n) (attSplit l r n w)).card +
                    (leftHalf2 (padLen n) (attSplit l r n w)).card +
                    (rightHalf1 (padLen n) (attSplit l r n w) w).card +
                    (rightHalf2 (padLen n) (attSplit l r n w) w).card +
                    capLeft (padLen n) (attSplit l r n w) (Nsum (padZ z)) +
                    capRight (padLen n) (attSplit l r n w) w (Nsum (padZ z)))) := by sorry

end SubsetSumPartialMatch.SubsetSum
