-- Prove2me | Theorems.hex_71.hex_2a.Thm_Nikodym_LowerBound_AlgebraInterface_eq_lineIdeal_of_le
-- name    : Nikodym.LowerBound.AlgebraInterface.eq_lineIdeal_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:43:50.40923+00:00
-- url     : https://prove2.me/theorems/712a4229-9cd3-58ea-bdab-902e58e65251
-- title:
--   Algebra Interface: eq line Ideal of le
-- statement:
--   Blueprint C08: for any `H : AlgebraInterface K d`, a prime of quotient dimension at most one
--   containing a line ideal is that line ideal (in fact independent of `H`).
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Interface.lean#L358-L362
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Interface.lean#L358-L362

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
open Nikodym.LowerBound.AlgebraInterface
variable (K)
variable {K}

theorem Nikodym.LowerBound.AlgebraInterface.eq_lineIdeal_of_le (_ : AlgebraInterface K d) {I : Ideal (MvPolynomial (Fin d) K)}
    (hI : I.IsPrime) (hdim : quotDim I ≤ 1) {b v : Fin d → K} (hv : v ≠ 0)
    (hle : I ≤ lineIdeal b v) : I = lineIdeal b v := by sorry
