-- Prove2me | Theorems.hex_bb.hex_0e.Thm_Nikodym_LowerBound_map_pointIdeal
-- name    : Nikodym.LowerBound.map_pointIdeal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:40:47.337985+00:00
-- url     : https://prove2.me/theorems/bb0ef8f5-e511-5880-a872-48e0d504a23f
-- title:
--   Lower Bound: map point Ideal
-- statement:
--   Blueprint TR6: the base change of the point ideal of `x` is the point ideal of the image
--   point `fun i ↦ algebraMap K K' (x i)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L340-L345
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L340-L345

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

theorem Nikodym.LowerBound.map_pointIdeal (x : Fin d → K) :
    (pointIdeal x).map ι = pointIdeal (fun i ↦ algebraMap K K' (x i)) := by sorry
