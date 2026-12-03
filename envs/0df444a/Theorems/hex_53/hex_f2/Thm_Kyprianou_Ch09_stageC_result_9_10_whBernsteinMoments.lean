-- Prove2me | Theorems.hex_53.hex_f2.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments
-- status  : Open
-- author  : @pageman
-- created : 2026-12-03T00:32:10.640479+00:00
-- url     : https://prove2.me/theorems/53f2e7cb-6208-5c53-9af1-3d00c30713c1
-- title:
--   Result 9.10, Wiener-Hopf/Bernstein step: the supremum law is a mixture of exponentials at the level of moments
-- statement:
--   The Wiener–Hopf/Bernstein input of Theorem 9.10 of Kyprianou (2006), Chapter 9, stated at the level of moments. Let $Y = \bar X_{e_q}$ be the running supremum of a Lévy process at an independent exponential horizon of rate $q > 0$. The Wiener–Hopf factorisation implies that the law of $Y$ has a completely monotone density on $(0, \infty)$ — equivalently, $Y$ is a mixture of exponential laws (plus a possible atom at $0$). At the level of moments this says: there is a measure $\rho$ on $[0, \infty)$ of total mass at most $1$ (the missing mass is the atom of $Y$ at $0$) such that for every $1 \le j \le n$,
--
--   $$\mathbb{E}[Y^j] = j! \int_0^\infty t^j \, \rho(dt),$$
--
--   the right-hand side being the $j$-th moment of a mixture of exponentials with mean parameters $t$. This statement mentions only the law of the supremum — no Appell polynomial appears in its conclusion — and it is exactly the structural input that the Appell sign arguments consume. It does not follow from the Appell family clauses: a two-point law for $Y$ satisfies those clauses and the moment conditions but is not a mixture of exponentials.
-- source:
--   Kyprianou (2006), Chapter 9, Theorem 9.10 (printed pp. 261-263) and the Wiener-Hopf factorisation of Chapter 8; Bernstein's theorem on completely monotone functions. Isolated as the crux child in the WORMHOLE/MDL v1.1 decomposition of Kyprianou.Ch09.stageC_result_9_10_evalZero.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments :
  ∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
    (jumpMeasure : Measure ℝ) (q : ℝ) (n : ℕ)
    (Q : ℕ → Polynomial ℝ)
    (hX : B1.SourceModel P X F)
    (hJump : B1.IsJumpMeasureFor P X jumpMeasure)
    (hn : 1 ≤ n) (hq : 0 < q)
    (hmoment : B1.PositiveJumpMoment jumpMeasure n)
    (hExp : B1.ExponentialHorizon ν q e)
    (hQ : B1.AppellPolynomialFamily (P.prod ν)
      (B1.expMaximum X e) n Q),
    ∃ ρ : Measure ℝ, ρ (Set.Ici 0) ≤ 1 ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ n →
        IntegrableOn (fun t : ℝ => t ^ j) (Set.Ici 0) ρ) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ n →
        Integrable (fun pair => (B1.expMaximum X e pair) ^ j) (P.prod ν)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ n →
        (∫ pair, (B1.expMaximum X e pair) ^ j ∂(P.prod ν)) =
          (Nat.factorial j : ℝ) * ∫ t in Set.Ici (0 : ℝ), t ^ j ∂ρ) := by
  sorry

end Kyprianou.Ch09
