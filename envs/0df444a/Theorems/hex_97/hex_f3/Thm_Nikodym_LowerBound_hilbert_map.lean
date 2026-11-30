-- Prove2me | Theorems.hex_97.hex_f3.Thm_Nikodym_LowerBound_hilbert_map
-- name    : Nikodym.LowerBound.hilbert_map
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:38:17.267231+00:00
-- url     : https://prove2.me/theorems/97f343ec-92dc-5d55-943b-b067d29e40b7
-- title:
--   Lower Bound: hilbert map
-- statement:
--   Blueprint TR2: the Hilbert function is invariant under base change,
--   `hilbert (I.map ι) t = hilbert I t`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L313-L318
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L313-L318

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

theorem Nikodym.LowerBound.hilbert_map (I : Ideal (MvPolynomial (Fin d) K)) (t : ℕ) :
    hilbert (I.map ι) t = hilbert I t := by sorry
