-- Prove2me | Theorems.hex_5c.hex_85.Thm_SYK_abs_beta_expectation_normHam_sq_le_exact
-- name    : SYK.abs_beta_expectation_normHam_sq_le_exact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:07:14.607785+00:00
-- url     : https://prove2.me/theorems/5c85c0ab-5042-5864-93a9-c17e10633061
-- title:
--   SYK: abs beta expectation norm Ham sq le exact
-- statement:
--   The finite-volume squared directional estimate, before simplifying the
--   binomial coefficient and normalization.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/SuperConcentration/Main.lean#L140-L194
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/SuperConcentration/Main.lean#L140-L194

module
public import Definitions.hex_31.hex_d8.Def_SYK_Model_GaussianDisorder
public import Mathlib.Probability.Moments.SubGaussian
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
public import Mathlib.Analysis.Matrix.Order
public import Definitions.hex_6f.hex_d6.Def_SYK_Probability_GaussianConcentration_Lipschitz
public import Definitions.hex_d5.hex_5d.Def_SYK_SuperConcentration_MajoranaBound
public import Definitions.hex_76.hex_ec.Def_SYK_SuperConcentration_Main
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators ComplexOrder ENNReal NNReal
open scoped MatrixOrder
open scoped Matrix.Norms.Operator
open MeasureTheory
open ProbabilityTheory
open SYK
open GaussianConcentration

theorem SYK.abs_beta_expectation_normHam_sq_le_exact
    {d : Type*} [Fintype d] [DecidableEq d]
    (P : Params) (β : NNReal) (M : MajoranaSystem P.N (Matrix d d ℂ))
    (ρ : Matrix d d ℂ) (hρ : IsDensityMatrix ρ)
    (V : CouplingSpace P.N P.q) :
    |(β : ℝ) * (expectation ρ (normalizedHamiltonian P M V)).re| ^ 2
      ≤ (((β : ℝ) * couplingScale P) ^ 2 *
        ((Nat.choose P.N (P.q - 1) : ℝ) / (P.q : ℝ))) * ‖V‖ ^ 2 := by sorry
