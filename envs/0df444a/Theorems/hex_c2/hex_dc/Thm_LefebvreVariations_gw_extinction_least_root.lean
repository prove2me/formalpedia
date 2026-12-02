-- Prove2me | Theorems.hex_c2.hex_dc.Thm_LefebvreVariations_gw_extinction_least_root
-- name    : LefebvreVariations.gw_extinction_least_root
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:48:25.997305+00:00
-- url     : https://prove2.me/theorems/c2dc013b-8fff-4d06-a5d8-6ed330c65c05
-- title:
--   Lefebvre's variations, No. 332 — on a theme by Galton and Watson: the extinction probability of a Galton-Watson process is the smallest root of the generating function equation
-- statement:
--   Let $(p_k)_{k\ge0}$ be a probability distribution on $\mathbb N$ with $p_1<1$ and finite mean $m=\sum_k k\,p_k<\infty$, let $f(s)=\sum_{k\ge0}p_k s^k$ be its generating function, and let $(Z_n)_{n\ge0}$ be the Galton–Watson process with offspring law $p$, $Z_0=1$, $Z_{n+1}=\sum_{i=0}^{Z_n-1}\xi_{n,i}$, where the $\xi_{n,i}$ are independent with law $p$. Then the extinction probability
--   $$
--   q=\mathbb P(Z_n=0\ \text{for some } n\ge0)
--   $$
--   is the smallest root of the equation $f(s)=s$ in $[0,1]$:
--   $$
--   q\in[0,1],\qquad f(q)=q,\qquad\text{and}\qquad q\le s\ \text{ for every } s\in[0,1] \text{ with } f(s)=s .
--   $$
--
--   This is the fixed-point characterisation of the extinction probability, the standard tool for computing it from the offspring distribution. It is the first of the two conclusions of the Galton–Watson extinction criterion; the second, that $q=1$ exactly when $m\le1$, is not part of this statement.
--
--   **Formalization Note** The offspring law is `p : PMF ℕ`; the numbers `ξ n i` (children of the `i`-th individual of generation `n`) are measurable, independent over `(n, i) ∈ ℕ × ℕ`, each with law `p`; `Z 0 = 1` and `Z (n+1) = ∑_{i < Z n} ξ n i` (an empty sum is `0`, so extinction is absorbing). The mean is finite as a `tsum` in `ENNReal`, and `p 1 < 1` excludes the degenerate case `Z n = 1` for all `n`. `f s` is `∑' k, (p k).toReal * s ^ k`. The conclusion is `IsLeast` of the set of roots in `[0,1]` at `P.real {ω | ∃ n, Z n ω = 0}`.
--
--   **Why this is a variation.** This varies GaltonWatson.extinction_criterion on the platform, an open theorem with two conclusions. It keeps only the first conjunct, that the extinction probability is the smallest root of f(s)=s in [0,1]; the parent also asserts that q=1 if and only if the mean is at most 1, which is omitted here. The statement is the textbook fixed-point characterisation (Athreya-Ney, Grimmett-Stirzaker; cited from memory, the criterion itself checked against Wikipedia), with the parent's exact hypotheses.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   Athreya and Ney, Branching Processes, Springer 1972, Chapter I, Section 5, Theorem 1; Grimmett and Stirzaker, Probability and Random Processes, Theorem 5.4.5; Durrett, Probability: Theory and Examples, Section 4.3 (all three cited from memory, theorem numbers not checked). The references are those of the platform's parent statement GaltonWatson.extinction_criterion.

import Mathlib

open MeasureTheory ProbabilityTheory

namespace LefebvreVariations

/-- First conjunct of the Galton–Watson extinction criterion: the extinction probability
`q = P(∃ n, Z n = 0)` of a Galton–Watson process with offspring law `p` is the smallest root of
`f s = s` in `[0,1]`, where `f s = ∑ p_k s^k`. -/
theorem gw_extinction_least_root
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : PMF ℕ) (hp1 : p 1 < 1) (hm : ∑' k : ℕ, (k : ENNReal) * p k ≠ ⊤)
    (ξ : ℕ → ℕ → Ω → ℕ) (hξ_meas : ∀ n i, Measurable (ξ n i))
    (hξ_indep : iIndepFun (fun ni : ℕ × ℕ => ξ ni.1 ni.2) P)
    (hξ_law : ∀ n i k, P (ξ n i ⁻¹' {k}) = p k)
    (Z : ℕ → Ω → ℕ) (hZ0 : ∀ ω, Z 0 ω = 1)
    (hZ : ∀ n ω, Z (n + 1) ω = ∑ i ∈ Finset.range (Z n ω), ξ n i ω) :
    IsLeast {s : ℝ | s ∈ Set.Icc 0 1 ∧ ∑' k : ℕ, (p k).toReal * s ^ k = s}
        (P.real {ω | ∃ n, Z n ω = 0}) := by
  sorry

end LefebvreVariations
