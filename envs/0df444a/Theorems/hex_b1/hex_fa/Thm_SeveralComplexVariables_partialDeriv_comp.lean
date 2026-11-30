-- Prove2me | Theorems.hex_b1.hex_fa.Thm_SeveralComplexVariables_partialDeriv_comp
-- name    : SeveralComplexVariables.partialDeriv_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:06:57.994595+00:00
-- url     : https://prove2.me/theorems/b1fa14b5-05af-502d-98f0-ecef38c0da91
-- title:
--   Several Complex Variables: partial Deriv comp
-- statement:
--   The coordinate chain rule, with an arbitrary complex normed outer target.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Derivatives.lean#L199-L206
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Derivatives.lean#L199-L206

module
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Definitions.hex_ec.hex_32.Def_SeveralComplexVariables_Basic
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function Set
open scoped Classical Topology
open SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
variable [CompleteSpace F]
omit [CompleteSpace F]

theorem SeveralComplexVariables.partialDeriv_comp {κ : Type*} [Fintype κ]
    {f : (ι → ℂ) → (κ → ℂ)} {g : (κ → ℂ) → F} {z : ι → ℂ}
    (hg : DifferentiableAt ℂ g (f z)) (hf : DifferentiableAt ℂ f z) (i : ι) :
    partialDeriv i (g ∘ f) z = ∑ j, complexJacobian f z j i • partialDeriv j g (f z) := by sorry
