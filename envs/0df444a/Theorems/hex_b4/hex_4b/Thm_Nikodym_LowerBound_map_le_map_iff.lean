-- Prove2me | Theorems.hex_b4.hex_4b.Thm_Nikodym_LowerBound_map_le_map_iff
-- name    : Nikodym.LowerBound.map_le_map_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:03:02.025232+00:00
-- url     : https://prove2.me/theorems/b44b37aa-bd58-5ca1-b6b3-c0a81889f0cb
-- title:
--   Lower Bound: map le map iff
-- statement:
--   Blueprint TR1: `I.map ι ≤ J.map ι ↔ I ≤ J`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L196-L199
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L196-L199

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

theorem Nikodym.LowerBound.map_le_map_iff (I J : Ideal (MvPolynomial (Fin d) K)) : I.map ι ≤ J.map ι ↔ I ≤ J := by sorry
