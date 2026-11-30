-- Prove2me | Theorems.hex_8c.hex_a4.Thm_DirichletTransform_carlsonAssociatedRecurrencePolynomial_raise_ne_zero
-- name    : DirichletTransform.carlsonAssociatedRecurrencePolynomial_raise_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:48:10.475191+00:00
-- url     : https://prove2.me/theorems/8ca410d4-27be-5b10-8957-73ca71a1f260
-- title:
--   Dirichlet Transform: carlson Associated Recurrence Polynomial raise ne zero
-- statement:
--   The first polynomial recurrence coefficient can be used to raise the exponent at
--   every upward step. The second regularity hypothesis of Carlson's reduction lemma is
--   exactly the one needed here.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Associated/ExponentReduction.lean#L38-L46
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Associated/ExponentReduction.lean#L38-L46

module
public import Definitions.hex_2c.hex_1d.Def_Carlson_Associated_LinearDependence
public import Definitions.hex_b9.hex_b3.Def_Carlson_Associated_Shift
public import Definitions.hex_3f.hex_97.Def_Carlson_R_AssociatedRecurrence
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_f9.hex_0f.Def_Carlson_R_Associated_ExponentReduction
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonAssociatedRecurrencePolynomial_raise_ne_zero
    {t : ℂ} (b z : ι → ℂ)
    (ht : IsCarlsonGammaRegular ((∑ i, b i) + t - Fintype.card ι + 2)) (m : ℕ) :
    (carlsonAssociatedRecurrencePolynomial 0 (-(t + m + 1))
      ((∑ i, b i) + t + m + 1) b).eval z ≠ 0 := by sorry
