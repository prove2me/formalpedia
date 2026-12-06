-- Prove2me | Theorems.hex_51.hex_6b.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_ladderAssembly
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_ladderAssembly
-- status  : Open
-- author  : @pageman
-- created : 2026-12-05T17:21:53.62287+00:00
-- url     : https://prove2.me/theorems/516bbd28-4fe4-51a3-94c2-7c39f4a0fe97
-- title:
--   Result 9.10, ladder repair K1 chain LADDER: the renewal assembly - the reciprocal supremum Laplace transform is Bernstein
-- statement:
--   Node LADDER of the ladder chain behind node K1 of the ladder repair of Theorem 9.10 of Kyprianou (2006), Chapter 9: the renewal assembly, which is the proof of Kyprianou's Theorem 7.11 read as a statement about the ascending Wiener-Hopf factor alone. Assume the first-passage factorisation of node FP at every level $a \ge 0$. Then the reciprocal Laplace transform $1/\varphi$ of the supremum $Y = \bar X_{e_q}$ at the exponential horizon is a Bernstein function: there exist a drift $d_0 \ge 0$ and a measure $\nu_H$ on $(0, \infty)$ with $\int (1 \wedge x)\, \nu_H(dx) < \infty$ such that $$\frac{1}{\varphi(\theta)} = 1 + d_0 \theta + \int_{(0,\infty)} (1 - e^{-\theta x})\, \nu_H(dx), \qquad \theta \ge 0.$$ The argument organises the first-passage identity over a discrete skeleton of levels $nh$: the successive upcrossing heights form a renewal process whose step law is a positive measure, the factorisation becomes a renewal equation $\varphi = A_h + B_h \varphi$ with $A_h$ and $B_h$ built from that measure, and the ratio $(1 - B_h)/A_h$ is in Bernstein form at skeleton scale; the limit $h \to 0$ is taken in the Bernstein class, which is closed under pointwise limits with a uniform $\int (1 \wedge x)$ bound. The resulting pair $(d_0, \nu_H)$ is the ladder data of the ascending ladder height subordinator, normalised by its killing rate: $1/\varphi(\theta) = \kappa(q, \theta)/\kappa(q, 0)$. No local time and no descending factor appear, which is what keeps the statement valid for lattice suprema (in the Poisson case $1/\varphi(\theta) = 1 + (1 - e^{-\theta})/q$) and for heavy negative jump tails. This node, with node FP, closes node K1.
-- source:
--   Kyprianou (2006), Chapter 7 (Theorem 7.11) and Chapter 9; node LADDER of the K1 ladder chain in the WORMHOLE/MDL v1.1 ladder repair of stageC_result_9_10_whBernsteinMoments_rep, 2026-12-06.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_ladderAssembly :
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
    (∀ (a θ : ℝ), 0 ≤ a → 0 ≤ θ →
        (∫ pair, Real.exp (-θ * B1.expMaximum X e pair) ∂(P.prod ν)) =
          (∫ pair, Real.exp (-θ * B1.expMaximum X e pair) *
              (if e pair.2 ≤ B1.firstWeakAbove X a pair.1 then 1 else 0) ∂(P.prod ν)) +
            (∫ pair, Real.exp (-θ * B1.expMaximum X e pair) ∂(P.prod ν)) *
              (∫ pair, Real.exp (-θ * (if h : B1.firstWeakAbove X a pair.1 = ⊤ then 0
                    else X (WithTop.untop _ h) pair.1)) *
                (if B1.firstWeakAbove X a pair.1 < e pair.2 then 1 else 0) ∂(P.prod ν))) →
    ∃ (d0 : ℝ) (νH : Measure ℝ),
      0 ≤ d0 ∧ νH (Set.Iic 0) = 0 ∧
      IntegrableOn (fun x : ℝ => min x 1) (Set.Ioi (0 : ℝ)) νH ∧
      (∀ θ : ℝ, 0 ≤ θ → 1 / (∫ pair, Real.exp (-θ * B1.expMaximum X e pair) ∂(P.prod ν)) =
        1 + d0 * θ + ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-θ * x)) ∂νH) := by
  sorry

end Kyprianou.Ch09
