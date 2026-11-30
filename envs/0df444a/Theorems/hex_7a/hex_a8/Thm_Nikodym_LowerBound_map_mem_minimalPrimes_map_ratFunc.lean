-- Prove2me | Theorems.hex_7a.hex_a8.Thm_Nikodym_LowerBound_map_mem_minimalPrimes_map_ratFunc
-- name    : Nikodym.LowerBound.map_mem_minimalPrimes_map_ratFunc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:17:10.869804+00:00
-- url     : https://prove2.me/theorems/7aa81efb-a08d-54b6-b49a-cdcbc3236917
-- title:
--   Lower Bound: map mem minimal Primes map rat Func
-- statement:
--   Blueprint TR5 (one inclusion): the extension of a minimal prime over `I` is a minimal prime
--   over `I.map ι`. A prime `q` with `I.map ι ≤ q ≤ J.map ι` contracts to a prime between `I` and
--   `J`, hence to `J`, so `J.map ι = (q.comap ι).map ι ≤ q`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Transfer.lean#L54-L66
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Transfer.lean#L54-L66

import Definitions.hex_79.hex_8a.Def_Nikodym_LowerBound_Algebra_BaseChange
import Definitions.hex_63.hex_26.Def_Nikodym_LowerBound_Algebra_BaseChangePrime
import Definitions.hex_d5.hex_2f.Def_Nikodym_LowerBound_Jets_LowerBound
import Definitions.hex_b4.hex_18.Def_Nikodym_LowerBound_Algebra_Transfer
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
local notation "ι" => (MvPolynomial.map (algebraMap K (RatFunc K)) :
  MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) (RatFunc K))

theorem Nikodym.LowerBound.map_mem_minimalPrimes_map_ratFunc {I J : Ideal (MvPolynomial (Fin d) K)}
    (hJ : J ∈ I.minimalPrimes) : J.map ι ∈ (I.map ι).minimalPrimes := by sorry
