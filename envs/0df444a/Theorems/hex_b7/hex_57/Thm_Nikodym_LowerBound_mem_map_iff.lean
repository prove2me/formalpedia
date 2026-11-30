-- Prove2me | Theorems.hex_b7.hex_57.Thm_Nikodym_LowerBound_mem_map_iff
-- name    : Nikodym.LowerBound.mem_map_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:02:23.130718+00:00
-- url     : https://prove2.me/theorems/b757d08c-efc7-5443-918f-bad3cc2adeed
-- title:
--   Lower Bound: mem map iff
-- statement:
--   Blueprint TR1: `ι f ∈ I.map ι ↔ f ∈ I`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L191-L193
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L191-L193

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

theorem Nikodym.LowerBound.mem_map_iff (I : Ideal (MvPolynomial (Fin d) K)) (f : MvPolynomial (Fin d) K) :
    ι f ∈ I.map ι ↔ f ∈ I := by sorry
