-- Prove2me | Theorems.hex_8a.hex_5b.Thm_Nikodym_LowerBound_lineIdeal_isPrime
-- name    : Nikodym.LowerBound.lineIdeal_isPrime
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:39:35.540054+00:00
-- url     : https://prove2.me/theorems/8a5b857b-43ba-5608-9465-a63ea1c37c1d
-- title:
--   Lower Bound: line Ideal is Prime
-- statement:
--   Blueprint F04: `λ_{b,v}` is a prime ideal (the kernel of a homomorphism into the domain
--   `K[T]`).
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L115-L116
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L115-L116

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {b v : Fin d → K}

theorem Nikodym.LowerBound.lineIdeal_isPrime (b v : Fin d → K) : (lineIdeal b v).IsPrime := by sorry
