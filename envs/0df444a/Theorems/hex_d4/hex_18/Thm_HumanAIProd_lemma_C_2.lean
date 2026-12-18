-- Prove2me | Theorems.hex_d4.hex_18.Thm_HumanAIProd_lemma_C_2
-- name    : HumanAIProd.lemma_C_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:53:46.582427+00:00
-- url     : https://prove2.me/theorems/d4183818-f956-542c-b9d5-b1918d04e1ff
-- title:
--   Lemma C.2 — derivative of p⋆(s, ā, q) for relaxed IARA/DARA (corrected: the D = 0 clause only under relaxed IARA/DARA)
-- statement:
--   Let $c(e)=\gamma e$ and let $p$ be a concave production function (Section 2 class) with $h$ increasing in both arguments, such that 1) $p$ is strictly concave, or 2) $p$ satisfies relaxed IARA, or 3) $p$ satisfies relaxed DARA (Definition C.1). Fix $s\ge0$ with $h(s,0)<x^\star$, $\bar a>0$ and $0<q<1$, write $e^\star=e^\star(s,\bar a,q)$, $x_1=e^\star+h(s,\bar a)$, $x_2=e^\star+h(s,0)$ and $D=q\,p''(x_1)+(1-q)p''(x_2)$. Then:
--   1. If $M(s,\bar a,q)>\gamma$: when $D\ne0$, $\bar a\mapsto p^\star(s,\bar a,q)$ has derivative $\frac{q(1-q)p'(x_2)p'(x_1)h_a(s,\bar a)}{D}\big(A(x_1)-A(x_2)\big)$; when $D=0$ and $p$ satisfies relaxed IARA or relaxed DARA, it has a derivative and the derivative is $\le0$.
--   2. If $M(s,\bar a,q)<\gamma$: the derivative is $q\,p'(h(s,\bar a))h_a(s,\bar a)$.
--
--   The paper also asserts the $D=0$ clause under option 1 (strict concavity); its proof (p. 36) claims $D=0$ occurs only under relaxed IARA or DARA, which is false. The restriction of that clause is a correction; see the differences below.
--
--   Differences from the source:
--   - encoding: functions of s, e, x, a ≥ 0 differentiable on [0, ∞) (one-sided at 0) → functions ℝ → ℝ differentiable on ℝ, with sign, monotonicity and concavity required on [0, ∞) only; reason: every such function extends to ℝ (Taylor polynomial at 0) without changing its values or derivatives at points ≥ 0, and the statement only evaluates at points ≥ 0
--   - encoding: limsup_{x→∞} p(x)/x < γ (p. 7) → p(x) ≤ c x for all large x, for some c < γ; reason: equivalent formulations
--   - reading: 'increasing' (h, λ, v, and b, w, φ of Appendix B.1) versus '(weakly) increasing' → 'increasing' is strict (StrictMonoOn), '(weakly) increasing' is MonotoneOn; reason: the paper marks weak monotonicity explicitly as '(weakly)' and calls h 'strictly increasing' in the proofs of Lemmas 4.3 and C.2 (p. 37)
--   - encoding: A(x) = −p''(x)/p'(x) → the platform definition arrowPrattCoefficient p x = −deriv (deriv p) x / deriv p x; reason: the same formula
--   - encoding: ∂p⋆/∂ā = value (resp. ≤ 0) → HasDerivAt (ā ↦ p⋆(s, ā, q)) value ā (resp. ∃ d ≤ 0 with HasDerivAt … d ā); reason: the paper's derivative statements assert the derivative exists
--   - correction: under each of options 1) strict concavity, 2) relaxed IARA, 3) relaxed DARA: when M > γ and D = 0, ∂p⋆/∂ā ≤ 0 → the D = 0 clause is asserted under options 2) and 3) only; under option 1) (strict concavity) the D ≠ 0 formula and case 2 are kept; reason: the proof's Case 1.2 (p. 36) claims D = 0 can only occur under relaxed IARA or DARA; a strictly concave p may have p'' = 0 at both points. Counterexample (strict concavity, M > γ, D = 0): p''(t) = −(t − 1)²(t − 2)²e^{−t}, h(s, a) = s + a, s = 1/2, ā = 1, q = 0.9, γ = 0.9p'(2) + 0.1p'(1); then ∂p⋆/∂ā ≈ 1.55 > 0 (checked numerically). Only the D = 0 clause under option 1 is removed
-- source:
--   Ali Aouad, Thodoris Lykouris and Huiying Zhong, Human-AI Productivity Paradoxes: Modeling the Interplay of Skill, Effort, and AI Assistance, arXiv:2605.11350v2, Lemma C.2, p. 35

import Definitions.hex_b2.hex_33.Def_HumanAIProd_Unreliable

namespace HumanAIProd

open MDPFinance.FinancialMarkets

/-- Lemma C.2 (arXiv:2605.11350v2, p. 35), corrected. Let `c(e) = γe` and `p` a concave production
function with `h` increasing in both arguments, satisfying 1) strict concavity, 2) relaxed IARA,
or 3) relaxed DARA. Fix `s` with `h(s, 0) < x⋆`, `ā > 0`, `0 < q < 1`, write `e⋆ = e⋆(s, ā, q)` and
`D = q p''(e⋆ + h(s, ā)) + (1 − q) p''(e⋆ + h(s, 0))`.
1. If `M(s, ā, q) > γ`: when `D ≠ 0`,
   `∂p⋆/∂ā = q(1 − q) p'(e⋆ + h(s, 0)) p'(e⋆ + h(s, ā)) h_a(s, ā)/D · (A(e⋆ + h(s, ā)) − A(e⋆ + h(s, 0)))`;
   when `D = 0` and `p` satisfies relaxed IARA or relaxed DARA, `∂p⋆/∂ā ≤ 0` (the correction: under
   strict concavity alone `D = 0` can occur with `∂p⋆/∂ā > 0`).
2. If `M(s, ā, q) < γ`: `∂p⋆/∂ā = q p'(h(s, ā)) h_a(s, ā)`. -/
theorem lemma_C_2 (p : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (γ s abar q : ℝ) (hγ : 0 < γ)
    (hp : IsProductionFn p γ) (hh : IsInteraction h)
    (hclass : StrictConcaveOn ℝ (Set.Ici 0) p ∨ IsRelaxedIARA p ∨ IsRelaxedDARA p)
    (hs : 0 ≤ s) (hhs : h s 0 < xstar p γ) (ha : 0 < abar) (hq0 : 0 < q) (hq1 : q < 1) :
    (γ < margBenefit p h s abar q →
        (Dsec p h γ s abar q ≠ 0 →
          HasDerivAt (fun b => pstar p h γ s b q)
            (q * (1 - q) * deriv p (effort p h γ s abar q + h s 0) *
                deriv p (effort p h γ s abar q + h s abar) * deriv (h s) abar /
                Dsec p h γ s abar q *
              (arrowPrattCoefficient p (effort p h γ s abar q + h s abar) -
                arrowPrattCoefficient p (effort p h γ s abar q + h s 0))) abar) ∧
        ((IsRelaxedIARA p ∨ IsRelaxedDARA p) → Dsec p h γ s abar q = 0 →
          ∃ d : ℝ, HasDerivAt (fun b => pstar p h γ s b q) d abar ∧ d ≤ 0)) ∧
      (margBenefit p h s abar q < γ →
        HasDerivAt (fun b => pstar p h γ s b q) (q * deriv p (h s abar) * deriv (h s) abar)
          abar) := by sorry

end HumanAIProd
