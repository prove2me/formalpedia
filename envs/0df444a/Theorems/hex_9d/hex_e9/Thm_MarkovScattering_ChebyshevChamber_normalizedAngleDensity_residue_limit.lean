-- Prove2me | Theorems.hex_9d.hex_e9.Thm_MarkovScattering_ChebyshevChamber_normalizedAngleDensity_residue_limit
-- name    : MarkovScattering.ChebyshevChamber.normalizedAngleDensity_residue_limit
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:37:33.084317+00:00
-- url     : https://prove2.me/theorems/9de94809-1291-5b2d-8c85-71ad8427616f
-- title:
--   The angular residue coefficient of a consecutive Chebyshev numerator
-- statement:
--   Let $d$ be an integer, $m=d-1$, $M=md$, and $\sin(M\theta_0)=0$, with $M\cos(M\theta_0)\ne0$. If the restricted numerator $N(\theta)=P(\cos(m\theta),\cos(d\theta))$ is continuous at $\theta_0$, the punctured limit of $(\theta-\theta_0)$ times the right-residue density is $N(\theta_0)\sin(m\theta_0)\sin(d\theta_0)/(M\cos(M\theta_0))$.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/0a613ca9ffe9ac5353c9338115bc09c7c380f6f1/MarkovScattering/ChebyshevChamberResidue.lean#L86-L126

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Definitions.hex_cb.hex_c5.Def_MarkovScattering_ChebyshevChamberResidue

open Filter Topology Polynomial Polynomial.Chebyshev Real MarkovScattering.ChebyshevChamber

theorem MarkovScattering.ChebyshevChamber.normalizedAngleDensity_residue_limit (d : ℤ) (hd : d ≠ 1) (P : ℝ → ℝ → ℝ)
    (θ₀ : ℝ) (hP : ContinuousAt (fun θ => P (cos (((d - 1 : ℤ) : ℝ) * θ))
      (cos ((d : ℝ) * θ))) θ₀)
    (hcut : sin ((((d - 1 : ℤ) : ℝ) * (d : ℝ)) * θ₀) = 0)
    (hder : (((d - 1 : ℤ) : ℝ) * (d : ℝ)) *
      cos ((((d - 1 : ℤ) : ℝ) * (d : ℝ)) * θ₀) ≠ 0) :
    Tendsto (fun θ => (θ - θ₀) * normalizedAngleDensity d P θ) (𝓝[≠] θ₀)
      (𝓝 ((P (cos (((d - 1 : ℤ) : ℝ) * θ₀)) (cos ((d : ℝ) * θ₀)) *
          sin (((d - 1 : ℤ) : ℝ) * θ₀) * sin ((d : ℝ) * θ₀)) /
        ((((d - 1 : ℤ) : ℝ) * (d : ℝ)) * cos ((((d - 1 : ℤ) : ℝ) * (d : ℝ)) * θ₀)))) := by sorry
