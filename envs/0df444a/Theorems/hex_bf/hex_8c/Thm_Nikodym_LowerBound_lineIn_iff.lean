-- Prove2me | Theorems.hex_bf.hex_8c.Thm_Nikodym_LowerBound_lineIn_iff
-- name    : Nikodym.LowerBound.lineIn_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:41:18.766131+00:00
-- url     : https://prove2.me/theorems/bf8ceb4b-a839-40ad-9079-4fe136d06624
-- title:
--   Lower Bound: line In iff
-- statement:
--   Blueprint F04: the line lies on `I` iff every element of `I` restricts to zero.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L246-L247
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L246-L247

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {b v : Fin d → K}

theorem Nikodym.LowerBound.lineIn_iff : LineIn I b v ↔ ∀ f ∈ I, lineRes b v f = 0 := by sorry
