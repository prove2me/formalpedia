-- Prove2me | Theorems.hex_bf.hex_e2.Thm_Nikodym_LowerBound_coeffProj_C
-- name    : Nikodym.LowerBound.coeffProj_C
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:28:31.670849+00:00
-- url     : https://prove2.me/theorems/bfe2efc3-5c23-52fb-bcfa-9abc2e0bb33a
-- title:
--   Lower Bound: coeff Proj C
-- statement:
--   Blueprint TR0: `coeffProj π` sends constants to constants.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L83-L87
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L83-L87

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

theorem Nikodym.LowerBound.coeffProj_C (π : K' →ₗ[K] K) (c : K') :
    coeffProj π (C c : MvPolynomial (Fin d) K') = C (π c) := by sorry
