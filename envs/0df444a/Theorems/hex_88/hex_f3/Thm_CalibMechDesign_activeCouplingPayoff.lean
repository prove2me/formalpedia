-- Prove2me | Theorems.hex_88.hex_f3.Thm_CalibMechDesign_activeCouplingPayoff
-- name    : CalibMechDesign.activeCouplingPayoff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:48:33.802296+00:00
-- url     : https://prove2.me/theorems/88f35bdf-6ca4-5bcb-93da-e3622fa733e9
-- title:
--   Payoff bound for a partially active coupling of type reports
-- statement:
--   Suppose the direct rule $r$ is ex ante IR and lacks profitable undetectable deviations for payoff $v$ and type law $f$. Let $B$ be a nonnegative matrix whose row and column marginals both equal $cf$, where $0\le c\le1$. Then
--   $$\sum_{t,j,a} B(t,j)r(a\mid j)v(a,t)+(1-c)\sum_t f(t)v(a_0,t)\le \sum_{t,a} f(t)r(a\mid t)v(a,t).$$
--
--   This bounds continuation payoffs when some paths stop participating.
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, https://arxiv.org/pdf/2512.17858v2, Appendix C.2.2, Proposition C.1, equations (C.48)–(C.50) and the participation argument.

import Definitions.hex_13.hex_a5.Def_CalibMechDesign_Dynamic
open CalibMechDesign Finset

theorem CalibMechDesign.activeCouplingPayoff {Θ A : Type*} [Fintype Θ] [Fintype A] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (v : A → Θ → ℝ) (r : Θ → A → ℝ) (a0 : A) (hdev : LacksPUD f v r)
    (hir : ExAnteIR f v a0 r) (c : ℝ) (hc : c ∈ Set.Icc (0:ℝ) 1)
    (B : Θ → Θ → ℝ) (hB : ∀ t j, 0 ≤ B t j)
    (hrow : ∀ t, ∑ j, B t j = c * f t) (hcol : ∀ j, ∑ t, B t j = c * f j) :
    (∑ t, ∑ j, B t j * ∑ a, r j a * v a t) + (1-c) * (∑ t, f t * v a0 t) ≤
      ∑ t, f t * ∑ a, r t a * v a t := by sorry
