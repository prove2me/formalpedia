-- Prove2me | Theorems.hex_81.hex_25.Thm_UnitaryProducts_hasDerivAt_walkLogIntegral
-- name    : UnitaryProducts.hasDerivAt_walkLogIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:20:44.744931+00:00
-- url     : https://prove2.me/theorems/8125fa4b-29b5-5285-9b00-7374d402a8f2
-- title:
--   Unitary Products: has Deriv At walk Log Integral
-- statement:
--   The first logarithm derivative obtained by differentiating its compact integral.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L538-L558
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L538-L558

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

theorem UnitaryProducts.hasDerivAt_walkLogIntegral {V D : ℝ → 𝕄} {a b s : ℝ}
    (hs : s ∈ Ioo a b) (hV : ContinuousOn V (Icc a b))
    (hD : ContinuousOn D (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt V (D x) x)
    (hu : ∀ x ∈ Icc a b, ∀ t ∈ Icc (0 : ℝ) 1, IsUnit (1 + t • (V x - 1))) :
    HasDerivAt (fun x ↦ walkLogIntegral (V x))
      (∫ t : ℝ in (0 : ℝ)..1,
        walkLogResolvent (V s) t * D s * walkLogResolvent (V s) t) s := by sorry
