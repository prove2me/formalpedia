-- Prove2me | Theorems.hex_4c.hex_08.Thm_Nikodym_LowerBound_hilbert_mono
-- name    : Nikodym.LowerBound.hilbert_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:09:49.634434+00:00
-- url     : https://prove2.me/theorems/4c080774-a669-5053-a9a5-0b9576877ed0
-- title:
--   Lower Bound: hilbert mono
-- statement:
--   Blueprint F02: the Hilbert function is monotone in `t`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/Defs.lean#L99-L100
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/Defs.lean#L99-L100

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {t : ℕ}

theorem Nikodym.LowerBound.hilbert_mono {s t : ℕ} (h : s ≤ t) : hilbert I s ≤ hilbert I t := by sorry
