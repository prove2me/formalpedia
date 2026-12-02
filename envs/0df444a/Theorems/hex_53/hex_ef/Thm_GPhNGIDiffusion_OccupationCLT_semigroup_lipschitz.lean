-- Prove2me | Theorems.hex_53.hex_ef.Thm_GPhNGIDiffusion_OccupationCLT_semigroup_lipschitz
-- name    : GPhNGIDiffusion.OccupationCLT.semigroup_lipschitz
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T16:14:43.803705+00:00
-- url     : https://prove2.me/theorems/53eff395-917b-56d1-8744-5a2f37e8a1b3
-- title:
--   Lipschitz smoothing of the diffusion semigroup: $|P_th(x)-P_th(y)|\le CK(t\wedge T_0)^{-1/2}|x-y|$
-- statement:
--   Let $P_th(x)=\mathbb E\,h(X^x_t)$ be the semigroup of the limiting diffusion (1.1), $dX_t=g(X_t)\,dt+\sigma\,dB_t$. There are constants $C>0$ and $T_0>0$ with the following property. For every measurable $h:\mathbb R^d\to\mathbb R$ with $|h|\le K$, every $t>0$, and all $x,y\in\mathbb R^d$,
--
--   $$
--   |P_th(x)-P_th(y)|\ \le\ \frac{C\,K}{\sqrt{t\wedge T_0}}\;|x-y| .
--   $$
--
--   In particular $\|\nabla P_th\|_\infty\le C\|h\|_\infty\,t^{-1/2}$ for $t\le T_0$. This is the Lipschitz (strong Feller) form of the small-time gradient estimate $|\nabla_uP_th(x)|\le C\|h\|_\infty|u|\,t^{-1/2}$, which follows from Bismut's formula (Lemma 3.3 with (3.15), as in (A.12)). It is the first ingredient of the gradient bound for the Stein solution in Proposition 3.1.
--
--   **Formalization Note** `semigroup P X t h x` is $\mathbb E\,h(X^x_t)$. Since the bound is stated as a Lipschitz estimate, it requires no differentiability of $P_th$.
-- source:
--   Jin, Pang, Xu, Xu, arXiv:2209.07361v1. Proof of Proposition 3.1 (ii), p. 23, eq. (A.12) (gradient bound |nabla P_t h| <= C ||h|| t^{-1/2}); Lemma 3.3 (Bismut formula) and Lemma 3.6 eq. (3.15).

import Mathlib
import Definitions.hex_de.hex_7b.Def_GPhNGIDiffusion_OccupationCLT_Diffusion
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GPhNGIDiffusion.OccupationCLT

theorem semigroup_lipschitz {d : ℕ} (M : Model d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsDiffusion M P B X) :
    ∃ C T₀ : ℝ, 0 < C ∧ 0 < T₀ ∧ ∀ h : E d → ℝ, Measurable h → ∀ K : ℝ, (∀ y, |h y| ≤ K) →
      ∀ t : ℝ≥0, 0 < t → ∀ x y : E d,
        |semigroup P X t h x - semigroup P X t h y| ≤
          C * K / Real.sqrt (min (t : ℝ) T₀) * ‖x - y‖ := by sorry

end GPhNGIDiffusion.OccupationCLT
