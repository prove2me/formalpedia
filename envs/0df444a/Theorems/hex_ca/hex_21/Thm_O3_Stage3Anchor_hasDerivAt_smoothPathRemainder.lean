-- Prove2me | Theorems.hex_ca.hex_21.Thm_O3_Stage3Anchor_hasDerivAt_smoothPathRemainder
-- name    : O3.Stage3Anchor.hasDerivAt_smoothPathRemainder
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:26:10.523797+00:00
-- url     : https://prove2.me/theorems/ca219791-f2fc-4663-8d5f-8564632ef522
-- title:
--   Stage3 Anchor: has Deriv At smooth Path Remainder
-- statement:
--   The Stage3 Anchor construction uses the has Deriv At smooth Path Remainder property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage3Descent.lean#L70-L90
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage3Descent.lean#L70-L90

import Definitions.hex_04.hex_3f.Def_O3_Stage3AnchorNorming
import Mathlib.Analysis.Convex.Deriv
import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
set_option autoImplicit true
open O3
open O3.Stage3Anchor

theorem O3.Stage3Anchor.hasDerivAt_smoothPathRemainder {d : ℕ} {p L : ℝ}
    {f : Vec d → ℝ} {grad : Vec d → Vec d}
    (hgrad : IsCoordinateGradient f grad) (x y : Vec d) (t : ℝ) :
    HasDerivAt (smoothPathRemainder p L f grad x y)
      (smoothPathRemainderDeriv p L grad x y t) t := by sorry
