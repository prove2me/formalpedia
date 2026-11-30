-- Prove2me | Theorems.hex_82.hex_3b.Thm_DirichletTransform_analyticOnNhd_carlsonRUnitIntervalIntegral_slit
-- name    : DirichletTransform.analyticOnNhd_carlsonRUnitIntervalIntegral_slit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:43:34.510045+00:00
-- url     : https://prove2.me/theorems/823bf69d-8b94-5be9-8db3-82ccafdd1a0d
-- title:
--   Dirichlet Transform: analytic On Nhd carlson RUnit Interval Integral slit
-- statement:
--   For positive beta exponents, the unit-interval integral is analytic in all Carlson
--   variables throughout the full product slit plane (Carlson's Theorem 6.8-1).
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SingleIntegral/UnitInterval.lean#L145-L220
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SingleIntegral/UnitInterval.lean#L145-L220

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
set_option maxHeartbeats 2000000

theorem DirichletTransform.analyticOnNhd_carlsonRUnitIntervalIntegral_slit
    (a a' : ℂ) (b : ι → ℂ) (ha : 0 < a.re) (ha' : 0 < a'.re) :
    AnalyticOnNhd ℂ (carlsonRUnitIntervalIntegral a a' b)
      carlsonRSlitDomain := by sorry
