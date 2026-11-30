-- Prove2me | Theorems.hex_d0.hex_06.Thm_Nikodym_LowerBound_exists_minimalPrimes_le
-- name    : Nikodym.LowerBound.exists_minimalPrimes_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:30:00.082299+00:00
-- url     : https://prove2.me/theorems/d00679c4-80fa-5ea8-a7b7-6ab66e676ea0
-- title:
--   Lower Bound: exists minimal Primes le
-- statement:
--   Blueprint A01 (6): every prime containing an ideal contains a minimal prime over it.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L382-L384
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Dimension.lean#L382-L384

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable (K : Type*) [Field K] {d : ℕ} (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime]
omit [I.IsPrime]

theorem Nikodym.LowerBound.exists_minimalPrimes_le {Q : Ideal (MvPolynomial (Fin d) K)} [Q.IsPrime] (h : I ≤ Q) :
    ∃ p ∈ I.minimalPrimes, p ≤ Q := by sorry
