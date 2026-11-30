-- Prove2me | Theorems.hex_8f.hex_b4.Thm_Nikodym_LowerBound_evPoly_eq
-- name    : Nikodym.LowerBound.evPoly_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:09:43.886269+00:00
-- url     : https://prove2.me/theorems/8fb4ca0e-00cf-43c3-b6da-2ce9580d965a
-- title:
--   Lower Bound: ev Poly eq
-- statement:
--   Blueprint A03: the eventual polynomial is determined by the function.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Interface.lean#L191-L194
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Interface.lean#L191-L194

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.evPoly_eq (h : ℕ → ℕ) {p : Polynomial ℚ}
    (hp : ∀ᶠ t : ℕ in atTop, (h t : ℚ) = p.eval (t : ℚ)) : evPoly h = p := by sorry
