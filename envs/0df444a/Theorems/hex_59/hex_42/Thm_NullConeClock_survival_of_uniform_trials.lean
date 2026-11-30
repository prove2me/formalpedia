-- Prove2me | Theorems.hex_59.hex_42.Thm_NullConeClock_survival_of_uniform_trials
-- name    : NullConeClock.survival_of_uniform_trials
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T09:19:48.410996+00:00
-- url     : https://prove2.me/theorems/5942732f-6f65-5f9b-84aa-12708fcc4acd
-- title:
--   Clock survival from cutoff-uniform variational trials
-- statement:
--   Fix $\Omega$ in a normed space. Let cutoff vectors $u_{L,k}$ converge along a proper filter in $k$ to $u_L$ for each $L>0$, and let $u_L\to u_*$ as $L\to\infty$. Suppose trial vectors $t_n$ converge to $\Omega$. For each $n$, assume its cutoff energy $E_{n,k}$ is eventually bounded by a constant $B_n$. If the minimum energy $M_{L,k}$ is eventually nonnegative and the variational inequality
--
--   $$
--   \|u_{L,k}-\Omega\|^2+M_{L,k}/L\leq\|t_n-\Omega\|^2+E_{n,k}/L
--   $$
--
--   holds eventually for each $n,L>0$, then $u_*=\Omega$. The criterion translates cutoff-uniform trial bounds into survival through the two successive limits.
-- source:
--   Original Prove2Me clock variational criterion motivated by Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, Eq. (5.5), https://arxiv.org/html/2611.34924v1#S5.E5.

import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
open Filter
open scoped Topology

theorem NullConeClock.survival_of_uniform_trials {H : Type*} [NormedAddCommGroup H]  {κ : Type*} {F : Filter κ} [F.NeBot]
    (Ω projected : H) (ψ : ℝ → H) (cutψ : ℝ → κ → H) (trial : ℕ → H)
    (minEnergy : ℝ → κ → ℝ) (trialEnergy : ℕ → κ → ℝ) (B : ℕ → ℝ)
    (first_limit : ∀ L, 0 < L → Tendsto (cutψ L) F (𝓝 (ψ L)))
    (second_limit : Tendsto ψ atTop (𝓝 projected))
    (approx : Tendsto trial atTop (𝓝 Ω))
    (positive : ∀ L, 0 < L → ∀ᶠ k in F, 0 ≤ minEnergy L k)
    (budget : ∀ n, ∀ᶠ k in F, trialEnergy n k ≤ B n)
    (minimizes : ∀ n L, 0 < L → ∀ᶠ k in F, ‖cutψ L k - Ω‖ ^ 2 + minEnergy L k / L ≤
      ‖trial n - Ω‖ ^ 2 + trialEnergy n k / L) :
    projected = Ω := by sorry
