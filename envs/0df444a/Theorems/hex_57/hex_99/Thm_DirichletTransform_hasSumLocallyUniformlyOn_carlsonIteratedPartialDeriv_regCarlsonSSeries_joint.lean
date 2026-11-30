-- Prove2me | Theorems.hex_57.hex_99.Thm_DirichletTransform_hasSumLocallyUniformlyOn_carlsonIteratedPartialDeriv_regCarlsonSSeries_joint
-- name    : DirichletTransform.hasSumLocallyUniformlyOn_carlsonIteratedPartialDeriv_regCarlsonSSeries_joint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:18:06.347764+00:00
-- url     : https://prove2.me/theorems/57999130-dbe3-5b97-bcb8-1b0cf41248f2
-- title:
--   Dirichlet Transform: has Sum Locally Uniformly On carlson Iterated Partial Deriv reg Carlson SSeries joint
-- statement:
--   Arbitrary mixed parameter/node derivatives of the exponential series may be taken
--   term by term, retaining locally uniform convergence.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Analytic.lean#L74-L83
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Analytic.lean#L74-L83

module
public import Definitions.hex_d5.hex_e4.Def_Carlson_S_Series
public import Definitions.hex_18.hex_1e.Def_Carlson_S_Analytic
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.hasSumLocallyUniformlyOn_carlsonIteratedPartialDeriv_regCarlsonSSeries_joint
    (is : List (Sum ι ι)) :
    HasSumLocallyUniformlyOn
      (fun n : ℕ => carlsonIteratedPartialDeriv is (fun q : Sum ι ι → ℂ =>
        (Nat.factorial n : ℂ)⁻¹ * regCarlsonR n (fun i => q (.inr i)) (fun i => q (.inl i))))
      (carlsonIteratedPartialDeriv is (fun q : Sum ι ι → ℂ =>
        regCarlsonSSeries (fun i => q (.inr i)) (fun i => q (.inl i)))) Set.univ := by sorry
