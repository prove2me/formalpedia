-- Prove2me | Theorems.hex_b1.hex_0b.Thm_Nikodym_LowerBound_finrank_degreeLT
-- name    : Nikodym.LowerBound.finrank_degreeLT
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:45:57.287053+00:00
-- url     : https://prove2.me/theorems/b10ba6a8-65f4-5d68-9e0a-4755cce5fd9f
-- title:
--   Lower Bound: finrank degree LT
-- statement:
--   Blueprint F04: `dim_K K[T]_{<n} = n`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L212-L213
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L212-L213

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (b v : Fin d → K)

theorem Nikodym.LowerBound.finrank_degreeLT (n : ℕ) : Module.finrank K (Polynomial.degreeLT K n) = n := by sorry
