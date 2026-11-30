-- Prove2me | Theorems.hex_79.hex_e9.Thm_Nikodym_LowerBound_sum_minimalPrimes_sup_map_ratFunc
-- name    : Nikodym.LowerBound.sum_minimalPrimes_sup_map_ratFunc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:30:39.981619+00:00
-- url     : https://prove2.me/theorems/79e91b8e-b902-5f55-832f-339e2b8beb51
-- title:
--   Lower Bound: sum minimal Primes sup map rat Func
-- statement:
--   Blueprint TR5: transport of a sum over the minimal primes of `I.map ι + (ι g)` to a sum over
--   the minimal primes of `I + (g)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Transfer.lean#L100-L105
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Transfer.lean#L100-L105

import Definitions.hex_79.hex_8a.Def_Nikodym_LowerBound_Algebra_BaseChange
import Definitions.hex_63.hex_26.Def_Nikodym_LowerBound_Algebra_BaseChangePrime
import Definitions.hex_d5.hex_2f.Def_Nikodym_LowerBound_Jets_LowerBound
import Definitions.hex_b4.hex_18.Def_Nikodym_LowerBound_Algebra_Transfer
import Theorems.hex_47.hex_1e.Thm_Nikodym_LowerBound_finite_minimalPrimes_sup

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
local notation "ι" => (MvPolynomial.map (algebraMap K (RatFunc K)) :
  MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) (RatFunc K))

theorem Nikodym.LowerBound.sum_minimalPrimes_sup_map_ratFunc (I : Ideal (MvPolynomial (Fin d) K))
    (g : MvPolynomial (Fin d) K) (φ : Ideal (MvPolynomial (Fin d) (RatFunc K)) → ℕ) :
    ∑ J ∈ (finite_minimalPrimes_sup (RatFunc K) (I.map ι) (ι g)).toFinset, φ J =
      ∑ J ∈ (finite_minimalPrimes_sup K I g).toFinset, φ (J.map ι) := by sorry
