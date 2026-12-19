-- Prove2me | Theorems.hex_bf.hex_3e.Thm_HumanAIProd_lemma_4_3
-- name    : HumanAIProd.lemma_4_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:54:39.159316+00:00
-- url     : https://prove2.me/theorems/bf3eb521-3c37-5c50-a0e7-14812f075e0b
-- title:
--   Lemma 4.3 — sign of ∂p⋆/∂ā via the ARA gap (corrected: D ≠ 0 in the interior case and h_a(s, ā) > 0)
-- statement:
--   Let $p$ be a strictly concave production function of the Section 2 class, let $h$ be increasing in both arguments with $h_a(s,\bar a)>0$, and let $c(e)=\gamma e$. Fix $s\ge0$ with $h(s,0)<x^\star$, $\bar a>0$ and $0<q<1$, and write $e^\star=e^\star(s,\bar a,q)$ and $D=q\,p''(e^\star+h(s,\bar a))+(1-q)p''(e^\star+h(s,0))$. Then $\bar a\mapsto p^\star(s,\bar a,q)$ is differentiable at $\bar a$ and
--   $$\operatorname{sgn}\frac{\partial p^\star}{\partial\bar a}(s,\bar a,q)=\begin{cases}\operatorname{sgn}\big(-(A(e^\star+h(s,\bar a))-A(e^\star+h(s,0)))\big),&M(s,\bar a,q)>\gamma\text{ and }D\ne0,\\1,&M(s,\bar a,q)<\gamma.\end{cases}$$
--   The conditions $D\ne0$ (interior case) and $h_a(s,\bar a)>0$ are not in the paper; both are corrections, listed below.
--
--   Differences from the source:
--   - encoding: functions of s, e, x, a ≥ 0 differentiable on [0, ∞) (one-sided at 0) → functions ℝ → ℝ differentiable on ℝ, with sign, monotonicity and concavity required on [0, ∞) only; reason: every such function extends to ℝ (Taylor polynomial at 0) without changing its values or derivatives at points ≥ 0, and the statement only evaluates at points ≥ 0
--   - encoding: limsup_{x→∞} p(x)/x < γ (p. 7) → p(x) ≤ c x for all large x, for some c < γ; reason: equivalent formulations
--   - reading: 'increasing' (h, λ, v, and b, w, φ of Appendix B.1) versus '(weakly) increasing' → 'increasing' is strict (StrictMonoOn), '(weakly) increasing' is MonotoneOn; reason: the paper marks weak monotonicity explicitly as '(weakly)' and calls h 'strictly increasing' in the proofs of Lemmas 4.3 and C.2 (p. 37)
--   - encoding: A(x) = −p''(x)/p'(x) → the platform definition arrowPrattCoefficient p x = −deriv (deriv p) x / deriv p x; reason: the same formula
--   - encoding: sgn ∂p⋆/∂ā(s, ā, q) = … → ∃ d, HasDerivAt (ā ↦ p⋆(s, ā, q)) d ā ∧ SignType.sign d = …; reason: the paper's statement presupposes the derivative exists
--   - correction: p strictly concave; the sign formula holds whenever M(s, ā, q) > γ → p strictly concave; the sign formula holds when M(s, ā, q) > γ and D = q p''(e⋆ + h(s, ā)) + (1 − q) p''(e⋆ + h(s, 0)) ≠ 0; reason: the proof (p. 37) reads strict concavity as p'' < 0, so D < 0; a strictly concave p may have p'' = 0 at both points (D = 0), and then the sign claim fails. Counterexample: p''(t) = −(t − 1)²(t − 2)²e^{−t}, p' = ∫ₓ^∞(t − 1)²(t − 2)²e^{−t}dt, p = ∫₀ˣp', h(s, a) = s + a, s = 1/2, ā = 1, q = 0.9, γ = 0.9p'(2) + 0.1p'(1): e⋆ = 1/2, D = 0, A(2) = A(1) = 0 so the printed sign is 0, but ∂p⋆/∂ā ≈ 1.55 > 0 (checked numerically by central differences). D ≠ 0 excludes exactly the case D = 0
--   - correction: no condition on h_a(s, ā) → h_a(s, ā) > 0; reason: both derivative formulas carry the factor h_a(s, ā) (p. 37: 'h is strictly increasing' is used for positivity), which is 0 at a stationary point of an increasing h. Counterexample: p = 1 − e^{−x}, γ = 1/2, h(s, a) = s + (a − 1)³ + 1, s = 0, ā = 1, q = 0.99: M ≈ 0.374 < γ, but ∂p⋆/∂ā = q p'(h) h_a = 0, so the sign is 0, not 1
-- source:
--   Ali Aouad, Thodoris Lykouris and Huiying Zhong, Human-AI Productivity Paradoxes: Modeling the Interplay of Skill, Effort, and AI Assistance, arXiv:2605.11350v2, Lemma 4.3, p. 14

import Definitions.hex_b2.hex_33.Def_HumanAIProd_Unreliable

namespace HumanAIProd

open MDPFinance.FinancialMarkets

/-- Lemma 4.3 (arXiv:2605.11350v2, p. 14), corrected. Let `p` be a strictly concave production
function, `h` increasing in both arguments with `h_a(s, ā) > 0` (added by the correction),
`c(e) = γe`, `h(s, 0) < x⋆`, `ā > 0` and `0 < q < 1`; write `e⋆ = e⋆(s, ā, q)` and
`D = q p''(e⋆ + h(s, ā)) + (1 − q) p''(e⋆ + h(s, 0))`. Then `ā ↦ p⋆(s, ā, q)` is differentiable at
`ā` and `sgn ∂p⋆/∂ā = sgn(−(A(e⋆ + h(s, ā)) − A(e⋆ + h(s, 0))))` if `M(s, ā, q) > γ` and `D ≠ 0`
(`D ≠ 0` added by the correction: a strictly concave `p` may have `p'' = 0` at both points),
`= 1` if `M(s, ā, q) < γ`. -/
theorem lemma_4_3 (p : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (γ s abar q : ℝ) (hγ : 0 < γ)
    (hp : IsProductionFn p γ) (hsc : StrictConcaveOn ℝ (Set.Ici 0) p)
    (hh : IsInteraction h) (hs : 0 ≤ s) (hhs : h s 0 < xstar p γ) (ha : 0 < abar)
    (hq0 : 0 < q) (hq1 : q < 1) (hha : 0 < deriv (h s) abar) :
    (γ < margBenefit p h s abar q → Dsec p h γ s abar q ≠ 0 →
        ∃ d : ℝ, HasDerivAt (fun b => pstar p h γ s b q) d abar ∧
          SignType.sign d =
            SignType.sign (-(arrowPrattCoefficient p (effort p h γ s abar q + h s abar) -
              arrowPrattCoefficient p (effort p h γ s abar q + h s 0)))) ∧
      (margBenefit p h s abar q < γ →
        ∃ d : ℝ, HasDerivAt (fun b => pstar p h γ s b q) d abar ∧ SignType.sign d = 1) := by sorry

end HumanAIProd
