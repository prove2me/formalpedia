-- Prove2me | Theorems.hex_57.hex_35.Thm_QuantumClockObstruction_uniform_loss_fails
-- name    : QuantumClockObstruction.uniform_loss_fails
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T09:32:58.673278+00:00
-- url     : https://prove2.me/theorems/57357914-6bd9-4346-ab1c-354411f4cf39
-- title:
--   Unrestricted cutoff loss fails to converge in an explicit positive-heat clock model
-- statement:
--   Let $\mu$ be the product of Lebesgue measure restricted to $(0,1]$ and to $(1/2,1]$. Set $a(0)=1$, $a(y)=\min(1,y^2)$ for $y\ne0$, and $h(y,v)=\max(a(y),\min(1,3-4v))$. For focusing cutoff $k\geq0$, define
--
--   $$
--   q_k=\int\frac{1}{\max(h(y,v),e^{-k})}\,d\mu(y,v).
--   $$
--
--   For a unit vector in the variational model, the cutoff overlap at clock scale $j+1$ is $(j+1)/(j+1+q_k)$. The corresponding worst loss
--
--   $$
--   \sup_{k\geq0}\left(1-\frac{j+1}{j+1+q_k}\right)
--   $$
--
--   does not tend to zero as $j\to\infty$. This gives an explicit obstruction when the focusing cutoff is unrestricted.
-- source:
--   Original Prove2Me quantum-resolvent obstruction motivated by Venkatesa Chandrasekaran, An algebraic quantization of gravity from the null cone, Eq. (A3.12), https://arxiv.org/html/2611.34924v1#A3.E12. Uses the public cutoff form bound https://prove2.me/theorems/519122cc-aacd-40b6-bdf3-9234780e1687.

import Definitions.hex_fd.hex_82.Def_NullConeGravity_cutoffClockForm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
open MeasureTheory Set Filter NullConeGravity
open scoped Topology InnerProductSpace

theorem QuantumClockObstruction.uniform_loss_fails {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ω : H) (hn : ‖ω‖ = 1) :
    let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc (0 : ℝ) 1)).prod
      (volume.restrict (Ioc (1 / 2 : ℝ) 1))
    let heat : ℝ → ℝ → ℝ := fun y v =>
      max (if y = 0 then 1 else min 1 (y ^ 2)) (min 1 (3 - 4 * v))
    let q : ℕ → ℝ := fun k =>
      ∫ p : ℝ × ℝ, (max (heat p.1 p.2) (Real.exp (-(k : ℝ))))⁻¹ ∂μ
    ¬ Tendsto (fun j : ℕ => ⨆ k : ℕ,
      1 - (inner ℂ ω (((((j : ℝ) + 1) / ((j : ℝ) + 1 + q k) : ℝ) : ℂ) • ω)).re)
      atTop (𝓝 0) := by sorry
