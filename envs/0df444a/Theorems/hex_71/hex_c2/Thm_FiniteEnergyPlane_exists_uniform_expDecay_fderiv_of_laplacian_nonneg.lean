-- Prove2me | Theorems.hex_71.hex_c2.Thm_FiniteEnergyPlane_exists_uniform_expDecay_fderiv_of_laplacian_nonneg
-- name    : FiniteEnergyPlane.exists_uniform_expDecay_fderiv_of_laplacian_nonneg
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-19T14:14:16.558729+00:00
-- url     : https://prove2.me/theorems/71c27322-505a-5562-9ccb-7e624f1e3a34
-- title:
--   Uniform exponential decay for subharmonic functions on a half-cylinder
-- statement:
--   Let $T,B,C\in\mathbb R$. There are $\mu>0$ and $K$, depending only on $T,B,C$, with the following property. Let $s_0\in\mathbb R$ and let $a:(s_0,\infty)\times\mathbb R\to\mathbb R$ be smooth and $1$-periodic in $t$, with
--   $$\|D^ka\|\le B\quad(k=1,2,3),\qquad \Delta a=a_{ss}+a_{tt}\ge0,$$
--   $$\Big|\int_0^1a_s(s,t)\,dt+T\Big|\le C\int_0^1\Delta a(s,t)\,dt\qquad(s>s_0).$$
--   Then for all $s>s_0$ and $t\in\mathbb R$
--   $$|a_s(s,t)+T|\le Ke^{-\mu(s-s_0)},\qquad |a_t(s,t)|\le Ke^{-\mu(s-s_0)},\qquad \Delta a(s,t)\le Ke^{-\mu(s-s_0)}.$$
--
--   **Role.** A uniform exponential decay estimate for subharmonic functions on a half-cylinder, stated purely in terms of one real function. It applies to the symplectization coordinate of pseudoholomorphic half-cylinders, and the constants do not depend on the function $a$. No bound on $a$ itself is assumed.
--
--   **Formalization note.** `a` is a function on `ℝ × ℝ`, smooth on `Ioi s₀ ×ˢ univ`; $\Delta a$ is written with `fderiv ℝ (fderiv ℝ a)`, and $\|D^ka\|$ is the norm of `iteratedFDeriv ℝ k a` for the sup norm on `ℝ × ℝ`.
-- source:
--   Auxiliary estimate; compare H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectisations I: Asymptotics, Ann. Inst. H. Poincare Anal. Non Lineaire 13 (1996)

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace FiniteEnergyPlane

open MeasureTheory Set
open scoped ContDiff

/-- Let `a(s, t)` be smooth on `(s₀, ∞) × ℝ`, `1`-periodic in `t`, with derivatives of orders `1, 2, 3` bounded by
`B` and `Δa ≥ 0`. If `|∫₀¹ ∂ₛa(s, t) dt + T| ≤ C ∫₀¹ Δa(s, t) dt` for every `s > s₀`, then `∂ₛa + T`, `∂ₜa` and `Δa` are
bounded by `K e^{-μ(s - s₀)}`, where `μ > 0` and `K` depend only on `T, B, C`. -/
theorem exists_uniform_expDecay_fderiv_of_laplacian_nonneg (T B C : ℝ) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ K : ℝ, ∀ (s₀ : ℝ) (a : ℝ × ℝ → ℝ),
      ContDiffOn ℝ ∞ a (Ioi s₀ ×ˢ univ) →
      (∀ s > s₀, ∀ t : ℝ, a (s, t + 1) = a (s, t) ∧
        (∀ k ∈ Finset.Icc 1 3, ‖iteratedFDeriv ℝ k a (s, t)‖ ≤ B) ∧
        0 ≤ fderiv ℝ (fderiv ℝ a) (s, t) (1, 0) (1, 0) +
          fderiv ℝ (fderiv ℝ a) (s, t) (0, 1) (0, 1)) →
      (∀ s > s₀, |(∫ t in (0:ℝ)..1, fderiv ℝ a (s, t) (1, 0)) + T| ≤
        C * ∫ t in (0:ℝ)..1, (fderiv ℝ (fderiv ℝ a) (s, t) (1, 0) (1, 0) +
          fderiv ℝ (fderiv ℝ a) (s, t) (0, 1) (0, 1))) →
      ∀ s > s₀, ∀ t : ℝ,
        |fderiv ℝ a (s, t) (1, 0) + T| ≤ K * Real.exp (-(μ * (s - s₀))) ∧
        |fderiv ℝ a (s, t) (0, 1)| ≤ K * Real.exp (-(μ * (s - s₀))) ∧
        fderiv ℝ (fderiv ℝ a) (s, t) (1, 0) (1, 0) +
          fderiv ℝ (fderiv ℝ a) (s, t) (0, 1) (0, 1) ≤ K * Real.exp (-(μ * (s - s₀))) := by
  sorry

end FiniteEnergyPlane
