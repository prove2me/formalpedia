-- Prove2me | Theorems.hex_a1.hex_d6.Thm_SYK_GaussianChaos_creation_ibp_of_expProductBounds
-- name    : SYK.GaussianChaos.creation_ibp_of_expProductBounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:59:47.325333+00:00
-- url     : https://prove2.me/theorems/a1d61792-a2a0-5e27-94ff-d610ecedadc7
-- title:
--   Gaussian Chaos: creation ibp of exp Product Bounds
-- statement:
--   A creation-operator step from exponential bounds for exactly the three
--   products that occur in the product rule. No integrability assumptions remain.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteIBP.lean#L345-L381
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteIBP.lean#L345-L381

module
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK SYK.GaussianChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem SYK.GaussianChaos.creation_ibp_of_expProductBounds
    (i : ι) (φ ψ : (ι → ℝ) → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ)
    (C c : ℝ) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (h0 : ∀ g, |φ g * ψ g| ≤
      C * Real.exp (c * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖))
    (h1 : ∀ g, |coordDeriv i φ g * ψ g| ≤
      C * Real.exp (c * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖))
    (h2 : ∀ g, |φ g * coordDeriv i ψ g| ≤
      C * Real.exp (c * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖)) :
    (∫ g, creation i φ g * ψ g ∂(Measure.pi fun _ : ι => gaussianReal 0 1)) =
      ∫ g, φ g * coordDeriv i ψ g ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by sorry
