-- Prove2me | Theorems.hex_ba.hex_c8.Thm_RandRegSparse_lemma_4_10
-- name    : RandRegSparse.lemma_4_10
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T22:38:06.416157+00:00
-- url     : https://prove2.me/theorems/bac8c745-ddf3-5cc5-8d22-b49b66d13a5f
-- title:
--   Lemma 4.10 — $F^*_{d,p}=q^d(1+o_d(1))$ and $F^*_{d,p}\le\epsilon$ at the degree (4.1)
-- statement:
--   Let $p\in(0,1)$, $q=1-p$.
--
--   1. There is $d_0$ such that every integer $d\ge d_0$ satisfies $q^d\le F^*_{d,p}\le q^d(1+9d^2p^2q^{d-2})$.
--   2. $F^*_{d,p}/q^d\to1$ as $d\to\infty$, that is, $F^*_{d,p}=q^d(1+o_d(1))$.
--   3. Let $c=[6p/(q\log(1/q))]^2$. There is $\epsilon_1>0$ such that for every $0<\epsilon<\epsilon_1$ and every integer $d\ge(\log(1/\epsilon)+c\epsilon\log^2(1/\epsilon))/\log(1/q)$, $F^*_{d,p}\le\epsilon$.
--
--   Differences from the source:
--   - reading: all sufficiently large d; o_d(1); sufficiently small ε → ∃ d₀ ∀ d ≥ d₀; the ratio F*/q^d tends to 1; ∃ ε₁ > 0 ∀ ε ∈ (0, ε₁); reason: standard meaning of the asymptotic phrases
-- source:
--   Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network Designs, arXiv:2606.14995v2, Lemma 4.10, p. 22

import Mathlib
import Definitions.hex_70.hex_93.Def_RandRegSparse_Fdp

namespace RandRegSparse

open Filter Topology

/-- **Lemma 4.10** (Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network
Designs, arXiv:2606.14995v2, Lemma 4.10, p. 22). For `p ∈ (0, 1)` and all sufficiently large `d`,
`q^d ≤ F*_{d,p} ≤ q^d(1 + 9d²p²q^{d−2})`. In particular `F*_{d,p} = q^d(1 + o_d(1))`, and
`F*_{d,p} ≤ ε` for `d` in (4.1) with `c = [6p/(q log(1/q))]²` and sufficiently small `ε`.

**Formalization Note.** "All sufficiently large `d`" is `∃ d₀, ∀ d ≥ d₀` (integers `d`).
`F* = q^d(1 + o_d(1))` is `F*_{d,p}/q^d → 1` as `d → ∞`. The last clause is
`∃ ε₁ > 0, ∀ ε ∈ (0, ε₁)`, every integer `d ≥ (log(1/ε) + cε log²(1/ε))/log(1/q)`. -/
theorem lemma_4_10 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    (∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      (1 - p) ^ d ≤ FdpStar d p ∧
        FdpStar d p ≤ (1 - p) ^ d * (1 + 9 * (d : ℝ) ^ 2 * p ^ 2 * (1 - p) ^ (d - 2))) ∧
    Tendsto (fun d : ℕ => FdpStar d p / (1 - p) ^ d) atTop (𝓝 1) ∧
    (∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ → ∀ d : ℕ,
      (Real.log (1 / ε) + (6 * p / ((1 - p) * Real.log (1 / (1 - p)))) ^ 2 * ε *
          Real.log (1 / ε) ^ 2) / Real.log (1 / (1 - p)) ≤ (d : ℝ) →
        FdpStar d p ≤ ε) := by sorry

end RandRegSparse
