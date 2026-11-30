-- Prove2me | Theorems.hex_c7.hex_29.Thm_Nikodym_LowerBound_PrivateFamily_eq_lineIdeal_of_quotDim_le_one
-- name    : Nikodym.LowerBound.PrivateFamily.eq_lineIdeal_of_quotDim_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:07:22.130057+00:00
-- url     : https://prove2.me/theorems/c729aad7-7055-484b-9644-f34af23f8ea7
-- title:
--   Private Family: eq line Ideal of quot Dim le one
-- statement:
--   Blueprint C08: a prime `I` of quotient dimension at most one containing the `e`-th line of
--   the family is the ideal of that line.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Counting/Curves.lean#L41-L43
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Counting/Curves.lean#L41-L43

import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_15.hex_6c.Def_Nikodym_LowerBound_Counting_Curves
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Nikodym.LowerBound.PrivateFamily
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] {E : Type*} [Fintype E] [Algebra F K] (P : PrivateFamily F d E)

theorem Nikodym.LowerBound.PrivateFamily.eq_lineIdeal_of_quotDim_le_one {I : Ideal (MvPolynomial (Fin d) K)} [I.IsPrime]
    (hdim : quotDim I ≤ 1) (e : E) (hle : I ≤ P.lineIdeal (K := K) e) : I = P.lineIdeal e := by sorry
