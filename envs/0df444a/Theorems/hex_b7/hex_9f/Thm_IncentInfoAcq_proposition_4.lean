-- Prove2me | Theorems.hex_b7.hex_9f.Thm_IncentInfoAcq_proposition_4
-- name    : IncentInfoAcq.proposition_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T22:01:40.337552+00:00
-- url     : https://prove2.me/theorems/b79f8308-cc14-5842-8433-d4e333413369
-- title:
--   Proposition 4 (Comparative Statics) — $c_1\le c_2$ with $c_2-c_1$ increasing gives $d^*(c_1)\le d^*(c_2)$ and $\lambda^*(c_2)\le\lambda^*(c_1)$
-- statement:
--   Suppose $\varphi$ satisfies increasing elasticity above 1 and $c_1 \le c_2$ (weakly increasing, lower semicontinuous costs with well-posed agent problems). If $c_2(\lambda) - c_1(\lambda)$ is weakly increasing in $\lambda$, then $d^*(c_1) \le d^*(c_2)$ and $\lambda^*(c_2) \le \lambda^*(c_1)$, where $d^*(c)$ is the Theorem 2 cutoff and $\lambda^*(c) = \lambda(d^*(c))$. In particular, if $c_2 = k c_1$ for some constant $k > 1$, then $d^*(c_1) \le d^*(c_2)$ and $\lambda^*(c_2) \le \lambda^*(c_1)$.
--
--   Differences from the source:
--   - encoding: d*(c) and λ*(c), the optimal cutoff and precision for cost c → for every d1, d2 with IsDstar ϕ c1 d1 and IsDstar ϕ c2 d2, and λ*(c) = λ(cutoff d*(c)); reason: d*(c) is the Theorem 2 cutoff (Appendix A notation); its existence is Theorem 2
--   - reading: cost functions (Appendix A: 'Without loss of generality, I assume that the cost function is weakly increasing') → c1, c2 MonotoneOn [0, ∞); reason: the appendix's standing assumption (p. 35, footnote 25)
--   - reading: 'every cost function', with λ(t) = max[argmax E(·; t) − c(·)] presupposed to exist (footnote 18, p. 12; p. 15) → costs with WellPosed ϕ c: for every admissible t, argmax_{λ ≥ 0} E(λ; t) − c(λ) has a largest element; reason: the paper's presupposition; read literally the result fails for c ≡ 0 and Gaussian ϕ (E(·; d) = 2Φ(λd) − 1 increases strictly to 1, so no transfer has an optimal precision and no transfer is optimal); it covers footnote 18's sufficient conditions and every test cost of the necessity proof (increasing, convex, C¹, tending to +∞)
--   - encoding: lower semicontinuous cost c(λ) of the precision λ ∈ [0, ∞) (p. 8) → c : ℝ → ℝ with LowerSemicontinuousOn c [0, ∞); reason: precisions are nonnegative; the values of c at negative arguments are never used
--   - encoding: transfers valued through a utility u, strictly increasing with u(0) = 0, u(1) = 1 (p. 9) → transfers paid in utils (u = id); reason: p. 10: equivalent and without loss of generality; the statement for a general u is this one after t ↦ u ∘ t
-- source:
--   F. Wu, Incentivizing Information Acquisition, arXiv:2410.13978v5, Proposition 4, Appendix A, p. 35; proof p. 55

import Mathlib
import Definitions.hex_4e.hex_f4.Def_IncentInfoAcq_OptimalCutoff

namespace IncentInfoAcq

/-- **Proposition 4** (Comparative Statics; arXiv:2410.13978v5, Appendix A, p. 35; proof p. 55).
Suppose that `ϕ` satisfies increasing elasticity above 1 and `c₁ ≤ c₂`. If `c₂(λ) − c₁(λ)` is weakly
increasing in `λ`, then `d*(c₁) ≤ d*(c₂)` and `λ*(c₂) ≤ λ*(c₁)`. In particular, if `c₂ = k c₁` for
some constant `k > 1`, then `d*(c₁) ≤ d*(c₂)` and `λ*(c₂) ≤ λ*(c₁)`.

**Formalization Note** `d*(c)` is the Theorem 2 cutoff (`IsDstar`) and `λ*(c) = λ(d*(c))`. Costs are
weakly increasing (Appendix A, footnote 25), lower semicontinuous, with a well-posed agent problem. -/
theorem proposition_4 (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (hIEA : IncreasingElasticityAbove ϕ 1)
    (c1 c2 : ℝ → ℝ) (hm1 : MonotoneOn c1 (Set.Ici 0)) (hm2 : MonotoneOn c2 (Set.Ici 0))
    (hl1 : LowerSemicontinuousOn c1 (Set.Ici 0)) (hl2 : LowerSemicontinuousOn c2 (Set.Ici 0))
    (hw1 : WellPosed ϕ c1) (hw2 : WellPosed ϕ c2) (hle : ∀ lam, 0 ≤ lam → c1 lam ≤ c2 lam) :
    (MonotoneOn (fun lam => c2 lam - c1 lam) (Set.Ici 0) →
      ∀ d1 d2, IsDstar ϕ c1 d1 → IsDstar ϕ c2 d2 →
        d1 ≤ d2 ∧ inducedPrecision ϕ c2 (cutoff d2) ≤ inducedPrecision ϕ c1 (cutoff d1)) ∧
    (∀ k : ℝ, 1 < k → (∀ lam, 0 ≤ lam → c2 lam = k * c1 lam) →
      ∀ d1 d2, IsDstar ϕ c1 d1 → IsDstar ϕ c2 d2 →
        d1 ≤ d2 ∧ inducedPrecision ϕ c2 (cutoff d2) ≤ inducedPrecision ϕ c1 (cutoff d1)) := by sorry

end IncentInfoAcq
