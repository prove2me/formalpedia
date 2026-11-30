-- Prove2me | Theorems.hex_b3.hex_29.Thm_Nikodym_LowerBound_isPrime_map_ratFunc
-- name    : Nikodym.LowerBound.isPrime_map_ratFunc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:45:31.858204+00:00
-- url     : https://prove2.me/theorems/b329b016-921c-5377-a86f-93b15955ef95
-- title:
--   Lower Bound: is Prime map rat Func
-- statement:
--   Blueprint TR4: **primes stay prime under the purely transcendental extension
--   `K ⊆ RatFunc K`.**
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChangePrime.lean#L276-L353
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChangePrime.lean#L276-L353

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_63.hex_26.Def_Nikodym_LowerBound_Algebra_BaseChangePrime
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {d : ℕ}
open Polynomial
attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem Nikodym.LowerBound.isPrime_map_ratFunc (I : Ideal (MvPolynomial (Fin d) K)) [hI : I.IsPrime] :
    (I.map (MvPolynomial.map (algebraMap K (RatFunc K)))).IsPrime := by sorry
