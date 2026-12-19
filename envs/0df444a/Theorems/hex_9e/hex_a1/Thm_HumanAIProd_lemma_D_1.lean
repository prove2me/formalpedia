-- Prove2me | Theorems.hex_9e.hex_a1.Thm_HumanAIProd_lemma_D_1
-- name    : HumanAIProd.lemma_D_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:49:55.922714+00:00
-- url     : https://prove2.me/theorems/9ea1aef1-af64-5a04-941d-815115a7c514
-- title:
--   Lemma D.1 — e⋆(s, ā, q) is decreasing in s, ā and q (h = s + a)
-- statement:
--   Let $p$ be a concave production function (Section 2 class), $c(e)=\gamma e$ and $h(s,a)=s+a$. The utility-maximizing effort $e^\star(s,\bar a,q)$ is (weakly) decreasing in $s\ge0$, in $\bar a\ge0$ and in $q\in[0,1]$ (each with the others fixed in their ranges).
--
--   Differences from the source:
--   - encoding: functions of s, e, x, a ≥ 0 differentiable on [0, ∞) (one-sided at 0) → functions ℝ → ℝ differentiable on ℝ, with sign, monotonicity and concavity required on [0, ∞) only; reason: every such function extends to ℝ (Taylor polynomial at 0) without changing its values or derivatives at points ≥ 0, and the statement only evaluates at points ≥ 0
--   - encoding: limsup_{x→∞} p(x)/x < γ (p. 7) → p(x) ≤ c x for all large x, for some c < γ; reason: equivalent formulations
-- source:
--   Ali Aouad, Thodoris Lykouris and Huiying Zhong, Human-AI Productivity Paradoxes: Modeling the Interplay of Skill, Effort, and AI Assistance, arXiv:2605.11350v2, Lemma D.1, p. 41

import Definitions.hex_b5.hex_e4.Def_HumanAIProd_Model

namespace HumanAIProd

open Set

/-- Lemma D.1 (arXiv:2605.11350v2, p. 41). For a concave production function `p`, `c(e) = γe`
and `h(s, a) = s + a`, the utility-maximizing effort `e⋆(s, ā, q)` is (weakly) decreasing in each
of `s ≥ 0`, `ā ≥ 0` and `q ∈ [0, 1]`. -/
theorem lemma_D_1 (p : ℝ → ℝ) (γ : ℝ) (hγ : 0 < γ) (hp : IsProductionFn p γ) :
    (∀ abar q, 0 ≤ abar → 0 ≤ q → q ≤ 1 →
        AntitoneOn (fun s => effort p (fun s a => s + a) γ s abar q) (Ici 0)) ∧
      (∀ s q, 0 ≤ s → 0 ≤ q → q ≤ 1 →
        AntitoneOn (fun abar => effort p (fun s a => s + a) γ s abar q) (Ici 0)) ∧
      (∀ s abar, 0 ≤ s → 0 ≤ abar →
        AntitoneOn (fun q => effort p (fun s a => s + a) γ s abar q) (Icc 0 1)) := by sorry

end HumanAIProd
