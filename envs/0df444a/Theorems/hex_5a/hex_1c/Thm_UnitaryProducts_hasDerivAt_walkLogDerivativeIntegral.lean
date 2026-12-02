-- Prove2me | Theorems.hex_5a.hex_1c.Thm_UnitaryProducts_hasDerivAt_walkLogDerivativeIntegral
-- name    : UnitaryProducts.hasDerivAt_walkLogDerivativeIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:20:48.841258+00:00
-- url     : https://prove2.me/theorems/5a1c31ef-d033-59e0-9ba4-34ae3f235dbe
-- title:
--   Unitary Products: has Deriv At walk Log Derivative Integral
-- statement:
--   The second logarithm derivative obtained from the differentiated resolvent sandwich.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L562-L593
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L562-L593

module
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
set_option autoImplicit true
@[expose] public section
public section
open Real Set UnitaryProducts.Corrector Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]

theorem UnitaryProducts.hasDerivAt_walkLogDerivativeIntegral {V D E : ℝ → 𝕄} {a b s : ℝ}
    (hs : s ∈ Ioo a b) (hV : ContinuousOn V (Icc a b))
    (hD : ContinuousOn D (Icc a b)) (hE : ContinuousOn E (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt V (D x) x)
    (hdd : ∀ x ∈ Ioo a b, HasDerivAt D (E x) x)
    (hu : ∀ x ∈ Icc a b, ∀ t ∈ Icc (0 : ℝ) 1, IsUnit (1 + t • (V x - 1))) :
    HasDerivAt
      (fun x ↦ ∫ t : ℝ in (0 : ℝ)..1,
        walkLogResolvent (V x) t * D x * walkLogResolvent (V x) t)
      (∫ t : ℝ in (0 : ℝ)..1,
        walkLogResolvent (V s) t * E s * walkLogResolvent (V s) t -
          (2 * t) • (walkLogResolvent (V s) t * D s * walkLogResolvent (V s) t *
            D s * walkLogResolvent (V s) t)) s := by sorry
