-- Prove2me | Theorems.hex_da.hex_8b.Thm_Nikodym_LowerBound_map_sup_span_singleton
-- name    : Nikodym.LowerBound.map_sup_span_singleton
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:45:55.168462+00:00
-- url     : https://prove2.me/theorems/da8bd10f-d1c2-535a-8677-eb70c2122fd2
-- title:
--   Lower Bound: map sup span singleton
-- statement:
--   Blueprint TR5: the base change of `I + (g)` is `I.map ι + (ι g)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Transfer.lean#L84-L86
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Transfer.lean#L84-L86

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

theorem Nikodym.LowerBound.map_sup_span_singleton (I : Ideal (MvPolynomial (Fin d) K)) (g : MvPolynomial (Fin d) K) :
    I.map ι ⊔ Ideal.span {ι g} = (I ⊔ Ideal.span {g}).map ι := by sorry
