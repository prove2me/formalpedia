-- Prove2me | Theorems.hex_83.hex_f6.Thm_RRV16_lemma_6_3
-- name    : RRV16.lemma_6_3
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-08T18:28:33.758822+00:00
-- url     : https://prove2.me/theorems/83f6c3fc-736c-5d85-b0db-998235bf83ca
-- title:
--   Lemma 6.3 — Anti-concentration for the lower-bound walk
-- statement:
--   At horizon $n$, let the independent signs have probability $e^{1/n}/(1+e^{1/n})$ of being positive, mean $m$, and standard deviation $\sigma$. There are positive constants $C,\delta_0$ such that, for fixed $0<\delta<\delta_0$ and all sufficiently large $n$, a centered prefix reaches $C\sigma\sqrt{t\log(\log(n)/\delta)}$ with probability at least $\delta$.
-- source:
--   Rogers, Roth, Ullman and Vadhan, arXiv:1605.08294v3, §6, Lemma 6.3 specialized as in the proof of Theorem 6.1, Equations (8)–(10). https://arxiv.org/pdf/1605.08294

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace RRV16

/-- Lemma 6.3 for the triangular array used in Theorem 6.1. At horizon `n` the
independent signs have the bias of randomized response with privacy parameter `1/n`.
Coordinate `j` indexes the prefix of length `j.val + 1`. -/
theorem lemma_6_3 :
    ∃ C δ₀ : ℝ, 0 < C ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₀ →
        ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
          ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (bits : Fin n → Ω → Bool),
            (∀ i, Measurable (bits i)) → iIndepFun bits P →
            let e := Real.exp (1 / (n : ℝ))
            let m := (e - 1) / (e + 1)
            let σ := Real.sqrt (1 - m ^ 2)
            (∀ i, P.real {ω | bits i ω = true} = e / (1 + e)) →
            let centeredPrefix (j : Fin n) (ω : Ω) :=
              ∑ i : Fin n, if i ≤ j then (if bits i ω then (1 : ℝ) else -1) - m else 0
            δ ≤ P.real {ω | ∃ j : Fin n,
              C * σ * Real.sqrt (((j.val : ℝ) + 1) * Real.log (Real.log (n : ℝ) / δ)) ≤
                centeredPrefix j ω} := by sorry

end RRV16
