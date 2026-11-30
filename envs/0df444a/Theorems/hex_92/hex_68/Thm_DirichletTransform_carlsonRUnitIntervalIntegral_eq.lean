-- Prove2me | Theorems.hex_92.hex_68.Thm_DirichletTransform_carlsonRUnitIntervalIntegral_eq
-- name    : DirichletTransform.carlsonRUnitIntervalIntegral_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:32:41.494739+00:00
-- url     : https://prove2.me/theorems/926899e9-8223-576f-ad0b-99cb7934effc
-- title:
--   Dirichlet Transform: carlson RUnit Interval Integral eq
-- statement:
--   Carlson's Theorem 6.8-1 in unit-interval form.  The homogeneity relation
--   `a + a' = ∑ i, b i` supplies the exponent at the endpoint `u = 1`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SingleIntegral/UnitInterval.lean#L232-L267
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SingleIntegral/UnitInterval.lean#L232-L267

module
public import Definitions.hex_2b.hex_b8.Def_Carlson_R_SingleIntegral_Series
public import Definitions.hex_f2.hex_e0.Def_Carlson_R_SingleIntegral_UnitInterval
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonRUnitIntervalIntegral_eq
    {a a' : ℂ} {b z : ι → ℂ}
    (ha : 0 < a.re) (ha' : 0 < a'.re)
    (hsum : a + a' = ∑ i, b i)
    (hb : b ∈ mvBetaConvergent)
    (hz : z ∈ carlsonRVariableDomain) :
    carlsonRUnitIntervalIntegral a a' b z =
      betaIntegral a a' * carlsonRIntegral (-a) b z := by sorry
