-- Prove2me | Theorems.hex_b5.hex_a7.Thm_Nikodym_LowerBound_evPoly_spec
-- name    : Nikodym.LowerBound.evPoly_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:59:01.731063+00:00
-- url     : https://prove2.me/theorems/b5a75671-f130-5cfa-aad9-f6c66b3a191c
-- title:
--   Lower Bound: ev Poly spec
-- statement:
--   Blueprint A03: if `h` is eventually polynomial, `evPoly h` is that polynomial.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Interface.lean#L183-L188
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Interface.lean#L183-L188

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.evPoly_spec (h : ℕ → ℕ)
    (hp : ∃ p : Polynomial ℚ, ∀ᶠ t : ℕ in atTop, (h t : ℚ) = p.eval (t : ℚ)) :
    ∀ᶠ t : ℕ in atTop, (h t : ℚ) = (evPoly h).eval (t : ℚ) := by sorry
