-- Prove2me | Theorems.hex_5e.hex_bb.Thm_RoughSurfaceScattering_lemma32_l2
-- name    : RoughSurfaceScattering.lemma32_l2
-- status  : Proved
-- author  : @もち
-- created : 2026-12-03T07:49:07.226578+00:00
-- url     : https://prove2.me/theorems/5ebb0f50-9e12-56bc-927c-d1246846bb44
-- title:
--   Lemma 3.2: an L2 criterion with the kernel (1+|s|)^{-3/2}
-- statement:
--   Let $F\in L^\infty(\mathbb R)$ and, for $0<A\le\infty$, $G_A(s)=\int_{-A}^A(1+|s-t|)^{-3/2}|F(t)|\,dt$. Suppose that for some $C,\varepsilon,A_0\ge0$ and all $A>A_0$
--   $$\int_{-A}^A|F|^2\le C\int_{\mathbb R\setminus[-A,A]}G_A^2+C\int_{-A}^A(G_\infty-G_A)G_A+\varepsilon .$$
--   Then $F\in L^2(\mathbb R)$ and $\int_{\mathbb R}|F|^2\le\varepsilon$.
--   This is Lemma 3.2 of the paper. Its hypothesis has $(G_\infty-G_A)G_\infty$, which is $\ge(G_\infty-G_A)G_A$ because $0\le G_A\le G_\infty$. So the form here, which is the one applied in the proof of Theorem 3.3, follows from it.
-- source:
--   C. Wu and J. Yang, arXiv:2406.06129v2, Lemma 3.2, quoting S. N. Chandler-Wilde and P. Monk, SIAM J. Math. Anal. 37 (2005), Lemma 6.2 ([23]); in the form applied in the proof of Theorem 3.3.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Lemma 3.2 ([23, Lemma 6.2]), in the form applied in the proof of Theorem 3.3: let
`F ∈ L^∞(ℝ)` and `G_A(s) = ∫_{-A}^{A} (1+|s-t|)^{-3/2} |F(t)| dt` (`G_∞` the integral over `ℝ`).
If for all `A > A₀`,
`∫_{-A}^{A} |F|² ≤ C ∫_{ℝ∖[-A,A]} G_A² + C ∫_{-A}^{A} (G_∞ - G_A) G_A + ε`,
then `F ∈ L²(ℝ)` and `∫ |F|² ≤ ε`. -/
theorem lemma32_l2 (F : ℝ → ℂ) (hFm : AEStronglyMeasurable F volume) (M : ℝ)
    (hFM : ∀ t, ‖F t‖ ≤ M) (C ε A0 : ℝ) (hC : 0 ≤ C) (hε : 0 ≤ ε) (hA0 : 0 ≤ A0)
    (hineq : ∀ A : ℝ, A0 < A →
      ∫ t in Set.Icc (-A) A, ‖F t‖ ^ 2 ≤
        C * (∫ s in (Set.Icc (-A) A)ᶜ,
            (∫ t in Set.Icc (-A) A, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * ‖F t‖) ^ 2) +
        C * (∫ s in Set.Icc (-A) A,
            ((∫ t, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * ‖F t‖) -
              ∫ t in Set.Icc (-A) A, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * ‖F t‖) *
            ∫ t in Set.Icc (-A) A, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * ‖F t‖) + ε) :
    Integrable (fun t => ‖F t‖ ^ 2) volume ∧ ∫ t, ‖F t‖ ^ 2 ≤ ε := by
  sorry

end RoughSurfaceScattering
