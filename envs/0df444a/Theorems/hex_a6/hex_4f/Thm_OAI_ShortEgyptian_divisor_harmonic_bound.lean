-- Prove2me | Theorems.hex_a6.hex_4f.Thm_OAI_ShortEgyptian_divisor_harmonic_bound
-- name    : OAI.ShortEgyptian.divisor_harmonic_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-15T23:49:06.604553+00:00
-- url     : https://prove2.me/theorems/a64fd5ef-f327-4434-acc4-2ad8173945e8
-- title:
--   Bound for $\sum_{d\le T}\tau(d)^r/d$ through a sum over prime reciprocals
-- statement:
--   For a positive integer $d$ let $\tau(d)$ be the number of positive divisors of $d$. For $r\in\mathbb{N}$ let $C_r=\sum_{j\ge 0}(j+2)^r(3/4)^j$ (a convergent series), and for real $T>1$ let
--   $H(T)=8+4\log\!\big(1+\tfrac{\log T}{\log 2}\big)$.
--   Then for every $r\in\mathbb{N}$ and every real $T\ge 2$,
--
--   $$
--   \sum_{d=1}^{\lfloor T\rfloor}\frac{\tau(d)^r}{d}\;\le\;\exp\big(C_r\,H(T)\big).
--   $$
--
--   Since $\exp(C_rH(T))=e^{8C_r}\,(1+\log_2 T)^{4C_r}$, the logarithmically weighted sum of $\tau(d)^r$ up to $T$ grows at most like a fixed power of $\log T$, with fully explicit constants.
--
--   In moment estimates for truncated divisor counts over short intervals, this bound controls the contribution of the integers that are covered by a divisor $d$ below the square root of the interval length.
--
--   **Formalization Note** In Lean, $\tau(d)$ is `d.divisors.card`, $C_r$ is `momentSeriesConst r` (defined as a `tsum`; the series converges), $H(T)$ is `primeRecipBound T`, and the summation range is `Icc 1 ⌊T⌋₊`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/NumberTheory/ShortEgyptian/SmoothBounds.lean#L74-L89

import Mathlib
import Definitions.hex_3c.hex_31.Def_ShortEgyptianFractions
import Definitions.hex_b3.hex_24.Def_OAI_NumberTheory_ShortEgyptian_Basic
import Definitions.hex_b1.hex_00.Def_OAI_NumberTheory_ShortEgyptian_FirstDerivative
import Definitions.hex_7a.hex_6d.Def_OAI_NumberTheory_ShortEgyptian_ReciprocalDifferences
import Definitions.hex_c6.hex_de.Def_OAI_NumberTheory_ShortEgyptian_IntervalDifferencing
import Definitions.hex_1b.hex_36.Def_OAI_NumberTheory_ShortEgyptian_IteratedDifferencing
import Definitions.hex_e3.hex_5e.Def_OAI_NumberTheory_ShortEgyptian_ParameterBounds
import Definitions.hex_b6.hex_9c.Def_OAI_NumberTheory_ShortEgyptian_FourierDiscrepancy
import Definitions.hex_f4.hex_b3.Def_OAI_NumberTheory_ShortEgyptian_WindowSpectrum
import Definitions.hex_12.hex_12.Def_OAI_NumberTheory_ShortEgyptian_WindowDiscrepancy
import Definitions.hex_f8.hex_ae.Def_OAI_NumberTheory_ShortEgyptian_EmpiricalDiscrepancy
import Definitions.hex_ae.hex_7f.Def_OAI_NumberTheory_ShortEgyptian_DivisorWeights
import Definitions.hex_e4.hex_7d.Def_OAI_NumberTheory_ShortEgyptian_TruncatedDivisors
import Definitions.hex_3b.hex_df.Def_OAI_NumberTheory_ShortEgyptian_SmoothBounds

open OAI OAI.ShortEgyptian
open scoped BigOperators
open Finset

theorem OAI.ShortEgyptian.divisor_harmonic_bound (r : ℕ) (T : ℝ) (hT : 2 ≤ T) :
    ∑ d ∈ Icc 1 ⌊T⌋₊, (d.divisors.card:ℝ)^r/d ≤
      Real.exp (momentSeriesConst r * primeRecipBound T) := by sorry
