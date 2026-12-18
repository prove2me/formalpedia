-- Prove2me | Theorems.hex_9a.hex_90.Thm_HumanAIProd_theorem_2
-- name    : HumanAIProd.theorem_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:54:27.261144+00:00
-- url     : https://prove2.me/theorems/9a90b6fc-d567-5ac8-a46a-ebef0b61eae4
-- title:
--   Theorem 2 — unreliable AI: under IARA p⋆ first decreases (then possibly increases); under DARA it increases
-- statement:
--   Let $p$ be a concave production function (Section 2 class), $h$ increasing in both arguments (and differentiable, $h\ge0$), $c(e)=\gamma e$ with $\gamma>0$, $s\ge0$ with $h(s,0)<x^\star$, and $0<q<1$. IARA and DARA are the strict notions of Definition 4.1 ($A=-p''/p'$ strictly increasing / decreasing on $[0,\infty)$), for strictly concave $p$ (Appendix C.1).
--   1. If $p$ is strictly concave and IARA, $\bar a\mapsto p^\star(s,\bar a,q)$ is initially decreasing then possibly increasing: either for some $\tau\in(0,\infty)$ it is strictly decreasing on $[0,\tau]$ and strictly increasing on $[\tau,\infty)$, or ($\tau=\infty$) it is strictly decreasing on $[0,\infty)$.
--   2. If $p$ is strictly concave and DARA, $\bar a\mapsto p^\star(s,\bar a,q)$ is (strictly) increasing on $[0,\infty)$.
--
--   Differences from the source:
--   - encoding: functions of s, e, x, a ≥ 0 differentiable on [0, ∞) (one-sided at 0) → functions ℝ → ℝ differentiable on ℝ, with sign, monotonicity and concavity required on [0, ∞) only; reason: every such function extends to ℝ (Taylor polynomial at 0) without changing its values or derivatives at points ≥ 0, and the statement only evaluates at points ≥ 0
--   - encoding: limsup_{x→∞} p(x)/x < γ (p. 7) → p(x) ≤ c x for all large x, for some c < γ; reason: equivalent formulations
--   - reading: 'increasing' (h, λ, v, and b, w, φ of Appendix B.1) versus '(weakly) increasing' → 'increasing' is strict (StrictMonoOn), '(weakly) increasing' is MonotoneOn; reason: the paper marks weak monotonicity explicitly as '(weakly)' and calls h 'strictly increasing' in the proofs of Lemmas 4.3 and C.2 (p. 37)
--   - encoding: A(x) = −p''(x)/p'(x) → the platform definition arrowPrattCoefficient p x = −deriv (deriv p) x / deriv p x; reason: the same formula
--   - reading: IARA / DARA (Definition 4.1) → A strictly increasing / strictly decreasing on [0, ∞), together with strict concavity of p on [0, ∞); reason: Appendix C.1 (p. 35): the standard definition is strict and restricted to strictly concave functions; the relaxed versions belong to Theorem C.3
--   - reading: 'initially decreasing then possibly increasing' / 'always increasing' → ∃ τ ∈ (0, ∞): StrictAntiOn [0, τ] ∧ StrictMonoOn [τ, ∞), or StrictAntiOn [0, ∞) (τ = ∞); StrictMonoOn [0, ∞); reason: the proof's threshold τ ∈ (0, ∞] with M > γ iff ā < τ
-- source:
--   Ali Aouad, Thodoris Lykouris and Huiying Zhong, Human-AI Productivity Paradoxes: Modeling the Interplay of Skill, Effort, and AI Assistance, arXiv:2605.11350v2, Theorem 2, p. 13

import Definitions.hex_b2.hex_33.Def_HumanAIProd_Unreliable

namespace HumanAIProd

open Set

/-- Theorem 2 (arXiv:2605.11350v2, p. 13). Let `p` be a concave production function, `h`
increasing in both arguments, `c(e) = γe`, `h(s, 0) < x⋆` and `0 < q < 1`. IARA and DARA are the
strict notions of Definition 4.1, for strictly concave `p` (Appendix C.1).
1. If `p` satisfies IARA, `ā ↦ p⋆(s, ā, q)` is initially decreasing then possibly increasing: for
   some `τ ∈ (0, ∞)` it is strictly decreasing on `[0, τ]` and strictly increasing on `[τ, ∞)`,
   or (`τ = ∞`) it is strictly decreasing on `[0, ∞)`.
2. If `p` satisfies DARA, `ā ↦ p⋆(s, ā, q)` is (strictly) increasing on `[0, ∞)`. -/
theorem theorem_2 (p : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (γ s q : ℝ) (hγ : 0 < γ)
    (hp : IsProductionFn p γ) (hh : IsInteraction h) (hs : 0 ≤ s) (hhs : h s 0 < xstar p γ)
    (hq0 : 0 < q) (hq1 : q < 1) :
    (StrictConcaveOn ℝ (Ici 0) p → IsIARA p →
        (∃ τ : ℝ, 0 < τ ∧ StrictAntiOn (fun abar => pstar p h γ s abar q) (Icc 0 τ) ∧
            StrictMonoOn (fun abar => pstar p h γ s abar q) (Ici τ)) ∨
          StrictAntiOn (fun abar => pstar p h γ s abar q) (Ici 0)) ∧
      (StrictConcaveOn ℝ (Ici 0) p → IsDARA p →
        StrictMonoOn (fun abar => pstar p h γ s abar q) (Ici 0)) := by sorry

end HumanAIProd
