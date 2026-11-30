-- Prove2me | Theorems.hex_80.hex_bb.Thm_Nikodym_LowerBound_coeffProj_map
-- name    : Nikodym.LowerBound.coeffProj_map
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:02:01.661432+00:00
-- url     : https://prove2.me/theorems/80bb49ae-4fe4-55fd-998b-a6ffa9d40de2
-- title:
--   Lower Bound: coeff Proj map
-- statement:
--   Blueprint TR0: if `π 1 = 1`, then `coeffProj π` is a left inverse of `ι`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L90-L94
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L90-L94

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_79.hex_8a.Def_Nikodym_LowerBound_Algebra_BaseChange
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {d : ℕ}
local notation "ι" => (MvPolynomial.map (algebraMap K K') :
  MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K')

theorem Nikodym.LowerBound.coeffProj_map {π : K' →ₗ[K] K} (hπ : π 1 = 1) (f : MvPolynomial (Fin d) K) :
    coeffProj π (ι f) = f := by sorry
