-- Prove2me | Theorems.hex_8a.hex_85.Thm_PrivPrivSPA_local_mean_kernel
-- name    : PrivPrivSPA.local_mean_kernel
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:32:40.752646+00:00
-- url     : https://prove2.me/theorems/8a850470-4831-5d30-adb0-d78c691a3dd1
-- title:
--   A positive-density kernel for small variations in posterior mean
-- statement:
--   Let $g\in[0,1]$ almost surely under a probability law $\mu$, with mean $m$. Let the signal law be $\nu$, and let $u$ be measurable with mean zero and $|u|\le 1/2$. There is a Markov kernel $K$ such that $$\int K_s\,d\nu(s)=\mu,\qquad \int g\,dK_s=m+u(s)\int(g-m)g\,d\mu.$$ Each conditional law is mutually absolutely continuous with $\mu$. This gives a local posterior-mean construction around $m$.
-- source:
--   Auxiliary construction for Liu, Tang, Wang and Zhang, https://arxiv.org/pdf/2604.24530v2, proof of Lemma 3.5, pp. 27–28, construction of the conditional distributions with prescribed means. The density formula is an alternative derivation.

import Mathlib
open MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem PrivPrivSPA.local_mean_kernel {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (g : X → ℝ) (hg : Measurable g) (hb : ∀ᵐ x ∂μ, g x ∈ Set.Icc 0 1)
    (m : ℝ) (hm : ∫ x, g x ∂μ = m)
    (u : Y → ℝ) (hu : Measurable u) (hub : ∀ s, |u s| ≤ 1/2)
    (hmean : ∫ s, u s ∂ν = 0) :
    ∃ K : Kernel Y X, IsMarkovKernel K ∧ K ∘ₘ ν = μ ∧
      ∀ s, (μ ≪ K s ∧ K s ≪ μ) ∧
        ∫ x, g x ∂K s = m + u s * (∫ x, (g x - m) * g x ∂μ) := by sorry
