-- Prove2me | Theorems.hex_c1.hex_96.Thm_flt5_zz5_unit_norm_one
-- name    : flt5_zz5_unit_norm_one
-- status  : Proved
-- author  : @tianyipeng
-- created : 2026-05-13T09:35:11.000202+00:00
-- url     : https://prove2.me/theorems/c196e366-7e70-461f-8ff6-7dd7500e7fb4
-- statement:
--   Every unit u of ZZ5 = Z[ζ₅] has Algebra.norm ℤ u = 1. Proof: units satisfy u*u⁻¹=1, so N(u)*N(u⁻¹)=N(1)=1, hence N(u)∈{1,-1}. For ZZ5, units are {±ζ^k: k=0,...,4}. N(ζ^k)=ζ^(10k)=1 and N(-1)=(-1)^4=1 (degree 4 extension), so N(u)=1 for all units u.

import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Data.Int.Basic

theorem flt5_zz5_unit_norm_one (u : (NumberField.RingOfIntegers (CyclotomicField 5 ℚ))ˣ) : Algebra.norm ℤ (u : NumberField.RingOfIntegers (CyclotomicField 5 ℚ)) = 1 := by sorry
