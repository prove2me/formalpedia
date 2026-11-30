-- Prove2me | Theorems.hex_6d.hex_ef.Thm_DirichletTransform_carlsonAssociatedRecurrencePolynomial_lower_ne_zero
-- name    : DirichletTransform.carlsonAssociatedRecurrencePolynomial_lower_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:47:13.049409+00:00
-- url     : https://prove2.me/theorems/6deff995-9a98-5076-99bf-ef863d086003
-- title:
--   Dirichlet Transform: carlson Associated Recurrence Polynomial lower ne zero
-- statement:
--   The last polynomial recurrence coefficient can be used to lower the exponent at
--   every downward step. Unlike the quotient presentation, this statement includes `a = 0`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Associated/ExponentReduction.lean#L21-L33
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Associated/ExponentReduction.lean#L21-L33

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

theorem DirichletTransform.carlsonAssociatedRecurrencePolynomial_lower_ne_zero [Nonempty ι]
    {t : ℂ} (ht : IsCarlsonGammaRegular (1 - t)) (b z : ι → ℂ)
    (hz : z ∈ carlsonRVariableDomain) (m : ℕ) :
    (carlsonAssociatedRecurrencePolynomial (Fintype.card ι) (-t + m)
      ((∑ i, b i) + t - m) b).eval z ≠ 0 := by sorry
