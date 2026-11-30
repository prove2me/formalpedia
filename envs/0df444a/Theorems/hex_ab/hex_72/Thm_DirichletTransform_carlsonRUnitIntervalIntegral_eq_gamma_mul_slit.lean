-- Prove2me | Theorems.hex_ab.hex_72.Thm_DirichletTransform_carlsonRUnitIntervalIntegral_eq_gamma_mul_slit
-- name    : DirichletTransform.carlsonRUnitIntervalIntegral_eq_gamma_mul_slit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:38:22.945134+00:00
-- url     : https://prove2.me/theorems/ab729ada-afa0-53e2-8169-5f1d17d79c88
-- title:
--   Dirichlet Transform: carlson RUnit Interval Integral eq gamma mul slit
-- statement:
--   Carlson's single-integral representation now holds on the full product slit plane.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitContinuation.lean#L167-L179
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitContinuation.lean#L167-L179

module
public import Definitions.hex_d6.hex_e9.Def_Carlson_R_SingleIntegral_Continuation
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Definitions.hex_cc.hex_44.Def_Carlson_R_SlitContinuation
set_option autoImplicit true
@[expose] public section
open Complex Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonRUnitIntervalIntegral_eq_gamma_mul_slit
    {a a' : ℂ} {b z : ι → ℂ} (ha : 0 < a.re) (ha' : 0 < a'.re)
    (hsum : a + a' = ∑ i, b i) (hz : z ∈ carlsonRSlitDomain) :
    carlsonRUnitIntervalIntegral a a' b z =
      (Gamma a * Gamma a') * regCarlsonRSlit (-a) b z := by sorry
