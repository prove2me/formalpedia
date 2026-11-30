-- Prove2me | Theorems.hex_be.hex_b3.Thm_MultiAccessLogspace_Halting_theorem_4_1_hoeffding
-- name    : MultiAccessLogspace.Halting.theorem_4_1_hoeffding
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:12:49.154486+00:00
-- url     : https://prove2.me/theorems/beb37bcb-3104-523b-ae53-d8ae5956dc8b
-- title:
--   Hoeffding: $\Pr[|S/N-p|>\varepsilon]\le 2e^{-2\varepsilon^2N}$
-- statement:
--   This is the concentration step in the proof of Theorem 4.1 (the MAJSAT algorithm), Hoeffding's inequality for an empirical mean.
--
--   Let $X_0,X_1,\dots$ be independent real random variables with values in $[0,1]$ and common mean $p$, let $N\ge1$ and $\varepsilon\ge0$. Then
--
--   $$
--   \Pr\Bigl[\,\Bigl|\frac1N\sum_{i<N}X_i-p\Bigr|>\varepsilon\Bigr]\ \le\ 2\exp\bigl(-2\varepsilon^2N\bigr).
--   $$
--
--   In the source, $X_j=\varphi(X^{(j)})$ indicates that the $j$-th random assignment satisfies $\varphi$, so $p=|\varphi^{-1}(1)|/2^n$. With $\varepsilon=2^{-(n+2)}$ and $N\ge2^{3n}$, the bound becomes
--
--   $$
--   \Pr\Bigl[\Bigl|\frac SN-\frac{|\varphi^{-1}(1)|}{2^n}\Bigr|>2^{-(n+2)}\Bigr]\le2\exp\bigl(-2\cdot2^{-2(n+2)}\cdot2^{3n}\bigr)=o(1).
--   $$
--
--   Together with the threshold test this gives the correctness of the algorithm.
--
--   **Formalization Note** Probabilities are `Measure.real`; independence is `iIndepFun`; the mean is the Bochner integral. The source fixes the timer values $Y^{(j)}$ (hence $N$) first; the inequality is applied conditionally on that choice.
-- source:
--   Hoza, Multi-Access Randomness Saves Space, Even for Halting Algorithms (STOC 2027 submission #92), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/92.pdf, Section 4, proof of Theorem 4.1, 'Correctness' (PDF p. 8): "by Hoeffding's inequality ... Pr[|S/N − |φ^{−1}(1)|/2^n| > 2^{−(n+2)}] ≤ 2 exp(−2·2^{−2·(n+2)}·2^{3n}) = o(1)"

import Mathlib

open MeasureTheory ProbabilityTheory Real

namespace MultiAccessLogspace.Halting

theorem theorem_4_1_hoeffding {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hrange : ∀ i ω, X i ω ∈ Set.Icc (0 : ℝ) 1) (p : ℝ) (hmean : ∀ i, ∫ ω, X i ω ∂P = p)
    (N : ℕ) (hN : 0 < N) (ε : ℝ) (hε : 0 ≤ ε) :
    P.real {ω | ε < |(∑ i ∈ Finset.range N, X i ω) / N - p|} ≤ 2 * exp (-2 * ε ^ 2 * N) := by sorry

end MultiAccessLogspace.Halting
