-- Prove2me | Theorems.hex_a5.hex_05.Thm_OAI_ShortEgyptian_centralBinom_le_with_prime_count
-- name    : OAI.ShortEgyptian.centralBinom_le_with_prime_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-15T23:55:33.894224+00:00
-- url     : https://prove2.me/theorems/a50566bf-0f0e-44bf-8bf4-343571491a5a
-- title:
--   Upper bound for $\binom{2n}{n}$ in terms of the number of primes in $(n,2n]$
-- statement:
--   For a natural number $n$ let $\Pi_n=\{p \text{ prime}: n<p\le 2n\}$ be the set of primes in the dyadic interval $(n,2n]$. For every natural number $n>2$,
--
--   $$
--   \binom{2n}{n}\;\le\;(2n)^{\lfloor\sqrt{2n}\rfloor}\cdot 4^{\lfloor 2n/3\rfloor}\cdot(2n)^{|\Pi_n|}.
--   $$
--
--   This is the upper half of the classical elementary argument for Bertrand's postulate. Combined with the lower bound $\binom{2n}{n}\ge 4^n/(2n+1)$ and after taking logarithms, it shows that $(n,2n]$ contains at least $c\,n/\log n$ primes for some absolute $c>0$ and all large $n$. In this way it provides a supply of primes in dyadic intervals.
--
--   **Formalization Note** In Lean, $\lfloor\sqrt{2n}\rfloor$ is `Nat.sqrt (2*n)`, $\lfloor 2n/3\rfloor$ is the natural-number division `2*n/3`, $\binom{2n}{n}$ is `n.centralBinom`, and $\Pi_n$ is `dyadicPrimes n`, defined as the primes in `Ioc n (2*n)`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/NumberTheory/ShortEgyptian/PrimeLists.lean#L10-L72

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
import Definitions.hex_92.hex_35.Def_OAI_NumberTheory_ShortEgyptian_DivisorMoments
import Definitions.hex_11.hex_2f.Def_OAI_NumberTheory_ShortEgyptian_PrimeLists

open OAI OAI.ShortEgyptian
open Finset

theorem OAI.ShortEgyptian.centralBinom_le_with_prime_count (n : ℕ) (hn : 2 < n) :
    n.centralBinom ≤ (2*n)^Nat.sqrt (2*n)*4^(2*n/3)*(2*n)^(dyadicPrimes n).card := by sorry
