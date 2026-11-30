-- Prove2me | Theorems.hex_65.hex_31.Thm_Nikodym_LowerBound_exists_ltSeries_length_eq_of_isIntegral
-- name    : Nikodym.LowerBound.exists_ltSeries_length_eq_of_isIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:50:13.007208+00:00
-- url     : https://prove2.me/theorems/65315dc9-5c9e-568c-b4d6-cf69e193a1c7
-- title:
--   Lower Bound: exists lt Series length eq of is Integral
-- statement:
--   Blueprint A01 (1), going up along chains: a strict chain of primes in `R` lifts to a strict
--   chain of the same length in an integral extension `S` (with injective structure map), whose last
--   element lies over the last element of the original chain.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L57-L82
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L57-L82

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

theorem Nikodym.LowerBound.exists_ltSeries_length_eq_of_isIntegral [Algebra.IsIntegral R S] [FaithfulSMul R S]
    (l : LTSeries (PrimeSpectrum R)) :
    ∃ L : LTSeries (PrimeSpectrum S), L.length = l.length ∧
      PrimeSpectrum.comap (algebraMap R S) L.last = l.last := by sorry
