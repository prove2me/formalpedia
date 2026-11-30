-- Prove2me | Theorems.hex_bf.hex_7a.Thm_SYK_GaussianChaos_integrable_hermiteMulti_mul_of_expGrowth
-- name    : SYK.GaussianChaos.integrable_hermiteMulti_mul_of_expGrowth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:58:04.610659+00:00
-- url     : https://prove2.me/theorems/bf7a9917-c7f7-575b-9198-11219957829b
-- title:
--   Gaussian Chaos: integrable hermite Multi mul of exp Growth
-- statement:
--   The left-hand side of the Hermite IBP formula is integrable under the
--   manuscript's exponential bound on `f`.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteIBP.lean#L592-L615
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteIBP.lean#L592-L615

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
omit [DecidableEq ι]

theorem SYK.GaussianChaos.integrable_hermiteMulti_mul_of_expGrowth (α : ι → ℕ)
    {f : (ι → ℝ) → ℝ} (hf : Continuous f)
    (Cf : ℝ) (hCf : 0 ≤ Cf)
    (hfb : ∀ g, |f g| ≤
      Cf * Real.exp (Cf * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖)) :
    Integrable (fun g => hermiteMulti α g * f g)
      (Measure.pi fun _ : ι => gaussianReal 0 1) := by sorry
