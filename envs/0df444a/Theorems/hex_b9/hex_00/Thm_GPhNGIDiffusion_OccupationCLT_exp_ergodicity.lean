-- Prove2me | Theorems.hex_b9.hex_00.Thm_GPhNGIDiffusion_OccupationCLT_exp_ergodicity
-- name    : GPhNGIDiffusion.OccupationCLT.exp_ergodicity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:21:07.590692+00:00
-- url     : https://prove2.me/theorems/b900428b-7054-5f3e-b80d-2bfd094c3260
-- title:
--   Exponential ergodicity: $|P_th(x)-\mu(h)|\le C\|h\|_\infty(1+|x|^2)e^{-ct}$
-- statement:
--   Let $(X^x_t)_{t\ge0}$ be the solution of the $GI/Ph/n+M$ limiting diffusion $dX_t=g(X_t)\,dt+\sigma\,dB_t$, $X_0=x$, and let $P_th(x)=\mathbb E\,h(X^x_t)$ be its Markov semigroup.
--
--   There are constants $C>0$ and $c>0$ such that for every invariant probability measure $\mu$ of $(X_t)$, every measurable $h:\mathbb R^d\to\mathbb R$ with $|h|\le K$, every starting point $x\in\mathbb R^d$ and every $t\ge0$,
--
--   $$
--   \bigl|P_th(x)-\mu(h)\bigr|\ \le\ C\,K\,(1+|x|^2)\,e^{-ct}.
--   $$
--
--   This is the total-variation part of Lemma A.1(ii) of the source, $\|P_t^*\delta_x-\mu\|_{\mathrm{TV}}\le\|P_t^*\delta_x-\mu\|_{\mathrm{TV},V}\le C(1+V(x))e^{-ct}$, written for test functions bounded by $K$ and combined with $V(x)\le C(1+|x|^2)$ from (A.2). It is the exponential ergodicity of Dieker–Gao (Theorem 3), and it is the input for the estimate of the Stein solution $f_h=-\int_0^\infty(P_th-\mu(h))\,dt$ in Lemma 3.2.
--
--   **Formalization Note** The constants $C,c$ do not depend on $\mu$, $h$, $K$, $x$ or $t$; the statement holds for every invariant probability measure, which also gives uniqueness of $\mu$.
-- source:
--   Jin, Pang, Xu, Xu, arXiv:2209.07361v1, Appendix A, Lemma A.1(ii) and eq. (A.2); Dieker–Gao, Positive recurrence of piecewise Ornstein–Uhlenbeck processes and common quadratic Lyapunov functions, Ann. Appl. Probab. 23 (2013), Theorem 3

import Mathlib
import Definitions.hex_de.hex_7b.Def_GPhNGIDiffusion_OccupationCLT_Diffusion
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GPhNGIDiffusion.OccupationCLT

theorem exp_ergodicity {d : ℕ} (M : Model d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsDiffusion M P B X) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ μ : Measure (E d), IsProbabilityMeasure μ →
      IsInvariant P X μ → ∀ (h : E d → ℝ), Measurable h → ∀ K : ℝ, (∀ y, |h y| ≤ K) →
      ∀ (x : E d) (t : ℝ≥0), |semigroup P X t h x - ∫ y, h y ∂μ| ≤
        C * K * (1 + ‖x‖ ^ 2) * Real.exp (-(c * t)) := by sorry

end GPhNGIDiffusion.OccupationCLT
