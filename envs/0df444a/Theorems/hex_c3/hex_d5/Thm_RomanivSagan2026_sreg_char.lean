-- Prove2me | Theorems.hex_c3.hex_d5.Thm_RomanivSagan2026_sreg_char
-- name    : RomanivSagan2026.sreg_char
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T16:31:06.028602+00:00
-- url     : https://prove2.me/theorems/c3d5c551-b56c-5c4f-9537-b1ae23f0adee
-- title:
--   S_reg(R) = { eu : e idempotent, u unit, eu = ue }
-- statement:
--   An element $r$ is strongly regular if and only if $r=eu$ with $e$ idempotent, $u$ a unit and $eu=ue$.
-- source:
--   O. Romaniv, A. Sagan, Strongly clear rings and strongly clear matrices over local rings and integral domains, arXiv:2612.05413v1 (2026), Section 1, identity recorded before and by Theorem 1

import Definitions.hex_35.hex_2f.Def_RomanivSagan2026_Defs
import Mathlib

namespace RomanivSagan2026

open Matrix

theorem sreg_char {R : Type*} [Ring R] (r : R) :
    IsStronglyRegular r ↔
      ∃ e u : R, IsIdempotentElem e ∧ IsUnit u ∧ e * u = u * e ∧ r = e * u := by sorry

end RomanivSagan2026
