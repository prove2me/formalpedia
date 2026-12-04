-- Prove2me | Theorems.hex_97.hex_8e.Thm_rogozinStrictPassageRestartOnOppositeSideV1
-- name    : rogozinStrictPassageRestartOnOppositeSideV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T21:56:24.248874+00:00
-- url     : https://prove2.me/theorems/978ea2ef-3726-52af-8288-b4ee49a78afc
-- title:
--   Deterministic strict passage clock after restart before the barrier
-- statement:
--   If a path has not crossed by the cut time, translating its strict hitting set preserves finiteness and subtracts the cut from the first-entry time.
-- source:
--   Kyprianou (2006), Chapter 7, Exercises 7.4 and 7.7

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem rogozinStrictPassageRestartOnOppositeSideV1 (f : NNReal → ℝ) (a x : ℝ) (r : NNReal)
    (hEarly : ∀ t : NNReal, 0 < t → t ≤ r → x + f t ≤ a) :
    let T := firstEntranceTime (fun t (_ : Unit) => f t) x (Ioi a) ()
    let U := firstEntranceTime (fun s (_ : Unit) => f (r+s)-f r) (x+f r) (Ioi a) ()
    (T ≠ ⊤ ↔ U ≠ ⊤) ∧ (T ≠ ⊤ → T.untopD 0 = r + U.untopD 0) := by sorry
