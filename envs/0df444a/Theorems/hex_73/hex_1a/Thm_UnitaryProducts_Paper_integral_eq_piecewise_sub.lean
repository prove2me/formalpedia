-- Prove2me | Theorems.hex_73.hex_1a.Thm_UnitaryProducts_Paper_integral_eq_piecewise_sub
-- name    : UnitaryProducts.Paper.integral_eq_piecewise_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:30:31.733178+00:00
-- url     : https://prove2.me/theorems/731ae704-3813-508b-b7cb-2c3ef3c8e387
-- title:
--   Paper: integral eq piecewise sub
-- statement:
--   Theorem 2.2, integration on closed pieces and collection of interior endpoints.
--   The derivative is assumed interval integrable; a regulated derivative suffices by
--   `Regulated.intervalIntegrable_on`. Repeated partition points are allowed.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RegulatedComparison.lean#L80-L96
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RegulatedComparison.lean#L80-L96

module
public import Definitions.hex_64.hex_3d.Def_UnitaryProducts_Comparison_SpectralWidth
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_67.hex_ba.Def_UnitaryProducts_Walks_LogarithmDerivativeBounds
public import Definitions.hex_5b.hex_25.Def_UnitaryProducts_Evolution_RegulatedComparison
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real MeasureTheory Matrix Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Paper.integral_eq_piecewise_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (m : ℕ) (p : ℕ → ℝ) (hp : Monotone p)
    (F : ℕ → ℝ → E) (f : ℝ → E) (S : Set ℝ) (hS : S.Countable)
    (hc : ∀ j ≤ m, ContinuousOn (F j) (Icc (p j) (p (j + 1))))
    (hd : ∀ j ≤ m, ∀ t ∈ Ioo (p j) (p (j + 1)), t ∉ S → HasDerivAt (F j) (f t) t)
    (hi : IntervalIntegrable f volume (p 0) (p (m + 1))) :
    (∫ t in p 0..p (m + 1), f t) = F m (p (m + 1)) - F 0 (p 0) -
      ∑ j ∈ Finset.range m, (F (j + 1) (p (j + 1)) - F j (p (j + 1))) := by sorry
