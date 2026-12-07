-- Prove2me | Theorems.hex_6a.hex_59.Thm_Kyprianou_Ch10_Bridges_reflected_first_hitting_matches_negative_entry
-- name    : Kyprianou.Ch10.Bridges.reflected_first_hitting_matches_negative_entry
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:12:32.153275+00:00
-- url     : https://prove2.me/theorems/6a599d75-aa67-505b-b50e-ef24e968102b
-- title:
--   Reflected upward hitting equals original negative entry at nonnegative start
-- statement:
--   On a path starting at a nonnegative level, the strict negative contact set is exactly the positive-time strict upward contact set of the zero-start reflected path.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Bridges.reflected_first_hitting_matches_negative_entry {Ω : Type} (X : Time → Ω → ℝ) (w : Ω) (x : ℝ)
    (hx : 0 ≤ x) (h0 : X 0 w = x) :
    (show Mass from Kyprianou.Ch03.firstHittingTime
      (fun t w => X 0 w - X t w) (Ioi x) w) = Levy.firstStrictNegative X w := by sorry
