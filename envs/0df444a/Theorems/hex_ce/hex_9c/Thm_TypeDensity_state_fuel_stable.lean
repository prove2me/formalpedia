-- Prove2me | Theorems.hex_ce.hex_9c.Thm_TypeDensity_state_fuel_stable
-- name    : TypeDensity.state_fuel_stable
-- status  : Proved
-- author  : @asving
-- created : 2026-10-16T14:31:56.290582+00:00
-- url     : https://prove2.me/theorems/ce9cd94d-ea8f-44a4-a1ee-be60dbeef495
-- title:
--   The fuel-based recursion is stable: any fuel `k > rank s` computes `stateLaw s`.
-- statement:
--   The fuel-based recursion is stable: any fuel `k > rank s` computes `stateLaw s`.
-- source:
--   TypeDensity/Formula/StateCombinatorics.lean#L332-L335

import Definitions.hex_39.hex_61.Def_TypeDensity_Basic
import Definitions.hex_19.hex_2c.Def_TypeDensity_Formula_LawAlgebra
import Definitions.hex_1c.hex_e9.Def_TypeDensity_Formula_StateCombinatorics
import Theorems.hex_71.hex_df.Thm_TypeDensity_children_valid
import Theorems.hex_cd.hex_28.Thm_TypeDensity_nonself_child_rank_lt
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.RegularLocalRing.Defs
set_option autoImplicit false

open TypeDensity
open scoped BigOperators ENNReal

theorem TypeDensity.state_fuel_stable (s : State) (hs : s.Valid) (k : ℕ) (hk : s.rank < k) :
    stateLawFuel k s = stateLaw s := by sorry
