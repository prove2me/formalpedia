-- Prove2me | Theorems.hex_6d.hex_dd.Thm_Nikodym_LowerBound_quotDim_lt_of_lt
-- name    : Nikodym.LowerBound.quotDim_lt_of_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:08:13.5653+00:00
-- url     : https://prove2.me/theorems/6dddf656-1670-53ee-8bcc-ad8de51b6cc3
-- title:
--   Lower Bound: quot Dim lt of lt
-- statement:
--   Blueprint C08: a strict inclusion of primes strictly decreases the quotient dimension. Any
--   `r ∈ J \ I` is a nonzero, hence non-zero-divisor, element of the domain `P_d ⧸ I` killed by the
--   surjection `P_d ⧸ I → P_d ⧸ J`, so `dim (P_d ⧸ J) + 1 ≤ dim (P_d ⧸ I)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Interface.lean#L134-L144
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Interface.lean#L134-L144

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.quotDim_lt_of_lt {I J : Ideal (MvPolynomial (Fin d) K)} [I.IsPrime] [J.IsPrime]
    (hIJ : I < J) : quotDim J < quotDim I := by sorry
