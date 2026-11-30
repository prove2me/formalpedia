-- Prove2me | Theorems.hex_a1.hex_b5.Thm_AvramDividend_Classical_avram_a07_pathwise_clipped_gaussian_taylor_of_bounded_energy
-- name    : AvramDividend.Classical.avram_a07_pathwise_clipped_gaussian_taylor_of_bounded_energy
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:29:59.018759+00:00
-- url     : https://prove2.me/theorems/a1b51d47-21c9-47ba-98ba-808fe387078d
-- title:
--   Pathwise stopped Gaussian Taylor remainder along a bounded-energy subsequence
-- statement:
--   For a continuous driving path and compact stopped controlled reserve values, the discounted clipped Taylor remainder after the full-grid masked linear and centred quadratic increments and clipped drift converges to zero along any cofinal grid subsequence with bounded full-grid squared driving increments.
-- source:
--   A07 local Taylor modulus and continuous final-cell clipping; deterministic portion of stopped stochastic Ito mesh.

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Set Filter
open scoped NNReal Topology
noncomputable section

theorem AvramDividend.Classical.avram_a07_pathwise_clipped_gaussian_taylor_of_bounded_energy (X Y : ℝ≥0 → ℝ)
    (hX : Continuous X) (ρ T : ℝ≥0) (hρ : ρ ≤ T)
    (v e : ℝ → ℝ) (a b l u c σ : ℝ)
    (hal : a < l) (hub : u < b) (hlu : l ≤ u)
    (hv : ContDiffOn ℝ 2 v (Ioo a b)) (he : ContDiff ℝ 2 e)
    (hY : ∀ t ≤ ρ, Y t ∈ Icc l u)
    (n : ℕ → ℕ) (hn : Tendsto n atTop atTop) :
  let step : ℕ → ℝ≥0 := fun m => T / ((m+1 : ℕ) : ℝ≥0)
  let s : ℕ → ℕ → ℝ≥0 := fun m i => (i : ℝ≥0)*step m
  let g : ℕ → ℕ → ℝ≥0 := fun m i => min (s m i) ρ
  let R : ℝ≥0 → ℝ := fun t => X t - (t : ℝ)*c
  let Z : ℕ → ℕ → ℝ := fun m i => Y (g m i) + X (g m (i+1)) - X (g m i)
  let A : ℕ → ℕ → ℝ := fun m i => if ρ ≤ s m i then 0 else
    e (s m i : ℝ)*deriv v (Y (s m i))
  let H : ℕ → ℕ → ℝ := fun m i => if ρ ≤ s m i then 0 else
    e (s m i : ℝ)*iteratedDeriv 2 v (Y (s m i))/2
  let S : ℕ → ℝ := fun m => ∑ i ∈ Finset.range (m+1),
    A m i * (R (s m (i+1))-R (s m i))
  let Q : ℕ → ℝ := fun m => ∑ i ∈ Finset.range (m+1),
    H m i * ((R (s m (i+1))-R (s m i))^2 - (step m : ℝ)*σ^2)
  let Drift : ℕ → ℝ := fun m => ∑ i ∈ Finset.range (m+1),
    (e (g m i : ℝ)*(c*deriv v (Y (g m i)) +
      σ^2/2*iteratedDeriv 2 v (Y (g m i))) +
      deriv e (g m i : ℝ)*v (Y (g m i))) *
      ((g m (i+1) : ℝ)-(g m i : ℝ))
  let Driver : ℕ → ℝ := fun m => ∑ i ∈ Finset.range (m+1),
    (e (g m (i+1) : ℝ)*v (Z m i)-e (g m i : ℝ)*v (Y (g m i)))
  (∃ K : ℝ, ∀ᶠ k in atTop,
    (∑ i ∈ Finset.range (n k+1), (X (s (n k) (i+1))-X (s (n k) i))^2) ≤ K) →
    Tendsto (fun k => Driver (n k)-S (n k)-Drift (n k)-Q (n k)) atTop (𝓝 0) := by sorry
