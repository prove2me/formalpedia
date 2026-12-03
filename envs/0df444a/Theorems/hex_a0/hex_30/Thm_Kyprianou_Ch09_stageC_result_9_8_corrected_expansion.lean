-- Prove2me | Theorems.hex_a0.hex_30.Thm_Kyprianou_Ch09_stageC_result_9_8_corrected_expansion
-- name    : Kyprianou.Ch09.stageC_result_9_8_corrected_expansion
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-02T21:44:22.327658+00:00
-- url     : https://prove2.me/theorems/a03024dd-dd41-518d-8a95-3036b0e10983
-- title:
--   Result 9.8 (corrected), expansion step: the Appell binomial expansion
-- statement:
--   The binomial expansion step of the corrected Lemma 9.8 of Kyprianou (2006), Chapter 9. Under the corrected polynomial-form Appell hypothesis family `C1.IsAppellUpToPolynomial` (each $Q_{k+1}$ agrees everywhere with a polynomial of degree at most $k+1$, $Q_0 \equiv 1$, and the ladder $Q_{k+1}' = (k+1) Q_k$ holds at every real point), the top polynomial satisfies, for all real $x, y$,
--
--   $$Q_n(x+y) = \sum_{k=0}^{n} \binom{n}{k} Q_k(y) x^{n-k}.$$
--
--   This is a pure algebra/analysis identity about the Appell family; it uses no integrability or sign hypothesis on $Y$. Combined with the moment clauses $\int Q_k(Y) \, dP = 0$ for $1 \le k \le n$ and $Q_0 \equiv 1$, it yields the corrected Lemma 9.8 mean-value identity $\int Q_n(x+Y) \, dP = x^n$ by termwise integration, which is the assembly recorded on the parent card `Kyprianou.Ch09.stageC_result_9_8_corrected`.
-- source:
--   Kyprianou (2006), Chapter 9, Lemma 9.8 (printed p. 251), corrected polynomial-form family in Definitions.Def_Kyprianou_Ch09_AppellSourceCorrected; expansion step isolated in the WORMHOLE/MDL decomposition of Kyprianou.Ch09.stageC_result_9_8_corrected.

import Mathlib
import Definitions.hex_29.hex_30.Def_Kyprianou_Ch09_AppellSourceCorrected
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

universe u

theorem stageC_result_9_8_corrected_expansion :
  ∀ {Ω : Type u} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (Y : Ω → ℝ) (n : ℕ) (Q : ℕ → ℝ → ℝ)
    (hQ : Kyprianou.Ch09.C1.IsAppellUpToPolynomial P Y n Q)
    (x y : ℝ),
    Q n (x + y) = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * Q k y * x ^ (n - k) := by
  sorry

end Kyprianou.Ch09
