-- Prove2me | Theorems.hex_cd.hex_b5.Thm_HoltzRH_landau_lemma
-- name    : HoltzRH.landau_lemma
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-04T13:08:05.444194+00:00
-- url     : https://prove2.me/theorems/cdb505fd-e3f5-5123-afe3-8e47a4b3fc89
-- title:
--   Landau's theorem for Mellin transforms of nonnegative functions
-- statement:
--   **Landau's theorem.** Let $A : (1,\infty) \to [0,\infty)$ be measurable and consider $F(z) = \int_1^\infty A(t)\, t^{-z}\, dt$.
--
--   1. If $\int_1^\infty A(t)\, t^{-\sigma}\, dt < \infty$ for some real $\sigma < \operatorname{Re} s$, then $F$ is holomorphic at $s$.
--   2. Let $\sigma_c$ be the infimum of the real $\sigma$ with $\int_1^\infty A(t)\, t^{-\sigma}\, dt < \infty$. Then $F$ has a singularity at $s = \sigma_c$: there is no function $h$ analytic at $\sigma_c$ with $h(z) = F(z)$ for all $z$ near $\sigma_c$ with $\operatorname{Re} z > \sigma_c$.
-- source:
--   O. Holtz, The Riemann Hypothesis for humans, arXiv:2612.03144, https://arxiv.org/abs/2612.03144, §3, citing Montgomery–Vaughan, Multiplicative Number Theory I, Lemma 15.1 (Landau)

import Mathlib

namespace HoltzRH
open MeasureTheory Set Filter Topology
theorem landau_lemma (A : ℝ → ℝ) (hm : Measurable A) (hpos : ∀ t : ℝ, 1 < t → 0 ≤ A t) :
    (∀ s : ℂ, (∃ σ : ℝ, σ < s.re ∧ IntegrableOn (fun t : ℝ => A t * t ^ (-σ)) (Ioi 1)) →
        AnalyticAt ℂ (fun z : ℂ => ∫ t in Ioi (1 : ℝ), (A t : ℂ) * (t : ℂ) ^ (-z)) s) ∧
    ∀ σc : ℝ, IsGLB {σ : ℝ | IntegrableOn (fun t : ℝ => A t * t ^ (-σ)) (Ioi 1)} σc →
      ¬ ∃ h : ℂ → ℂ, AnalyticAt ℂ h σc ∧
        ∀ᶠ z in 𝓝 (σc : ℂ), σc < z.re → h z = ∫ t in Ioi (1 : ℝ), (A t : ℂ) * (t : ℂ) ^ (-z) := by
  sorry
end HoltzRH
