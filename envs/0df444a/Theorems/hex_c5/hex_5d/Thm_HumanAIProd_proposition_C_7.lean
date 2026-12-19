-- Prove2me | Theorems.hex_c5.hex_5d.Thm_HumanAIProd_proposition_C_7
-- name    : HumanAIProd.proposition_C_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:49:52.517833+00:00
-- url     : https://prove2.me/theorems/c55d12dc-07a4-59a5-8922-5cf4f91391a4
-- title:
--   Proposition C.7 — full adaptation: e_full decreasing and p_full increasing in s, ā and q
-- statement:
--   Let $p$ be a concave production function (Section 2 class), $h$ a skill–AI interaction function and $c(e)=\gamma e$. The full-adaptation effort $e_{\rm full}(s,\bar a,q)=q\,e^\star(s,\bar a)+(1-q)e^\star(s,0)$ is (weakly) decreasing, and the productivity $p_{\rm full}(s,\bar a,q)=q\,p(e^\star(s,\bar a)+h(s,\bar a))+(1-q)p(e^\star(s,0)+h(s,0))$ is (weakly) increasing, in each of $s\ge0$, $\bar a\ge0$ and $q\in(0,1]$ (the others fixed).
--
--   Differences from the source:
--   - encoding: functions of s, e, x, a ≥ 0 differentiable on [0, ∞) (one-sided at 0) → functions ℝ → ℝ differentiable on ℝ, with sign, monotonicity and concavity required on [0, ∞) only; reason: every such function extends to ℝ (Taylor polynomial at 0) without changing its values or derivatives at points ≥ 0, and the statement only evaluates at points ≥ 0
--   - encoding: limsup_{x→∞} p(x)/x < γ (p. 7) → p(x) ≤ c x for all large x, for some c < γ; reason: equivalent formulations
--   - reading: 'increasing' (h, λ, v, and b, w, φ of Appendix B.1) versus '(weakly) increasing' → 'increasing' is strict (StrictMonoOn), '(weakly) increasing' is MonotoneOn; reason: the paper marks weak monotonicity explicitly as '(weakly)' and calls h 'strictly increasing' in the proofs of Lemmas 4.3 and C.2 (p. 37)
-- source:
--   Ali Aouad, Thodoris Lykouris and Huiying Zhong, Human-AI Productivity Paradoxes: Modeling the Interplay of Skill, Effort, and AI Assistance, arXiv:2605.11350v2, Proposition C.7, p. 40

import Definitions.hex_b5.hex_e4.Def_HumanAIProd_Model

namespace HumanAIProd

open Set

/-- Proposition C.7 (arXiv:2605.11350v2, p. 40). For a concave production function `p` and
`c(e) = γe`, the full-adaptation effort `e_full(s, ā, q)` is (weakly) decreasing and the
productivity `p_full(s, ā, q)` is (weakly) increasing in each of `s ≥ 0`, `ā ≥ 0` and
`q ∈ (0, 1]` (Appendix C.6 takes `q > 0`). -/
theorem proposition_C_7 (p : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (γ : ℝ) (hγ : 0 < γ)
    (hp : IsProductionFn p γ) (hh : IsInteraction h) :
    (∀ abar q, 0 ≤ abar → 0 < q → q ≤ 1 →
        AntitoneOn (fun s => effortFull p h γ s abar q) (Ici 0) ∧
          MonotoneOn (fun s => prodFull p h γ s abar q) (Ici 0)) ∧
      (∀ s q, 0 ≤ s → 0 < q → q ≤ 1 →
        AntitoneOn (fun abar => effortFull p h γ s abar q) (Ici 0) ∧
          MonotoneOn (fun abar => prodFull p h γ s abar q) (Ici 0)) ∧
      (∀ s abar, 0 ≤ s → 0 ≤ abar →
        AntitoneOn (fun q => effortFull p h γ s abar q) (Ioc 0 1) ∧
          MonotoneOn (fun q => prodFull p h γ s abar q) (Ioc 0 1)) := by sorry

end HumanAIProd
