-- Prove2me | Theorems.hex_50.hex_e4.Thm_APFPaper5_K1_Foundation_no_record_ledger_has_turnTable
-- name    : APFPaper5.K1.Foundation.no_record_ledger_has_turnTable
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-12-02T22:48:29.249833+00:00
-- url     : https://prove2.me/theorems/50e4acea-8233-5b6b-ac39-9822f719a944
-- title:
--   A table excluded by the record triangle
-- statement:
--   For any three Boolean record marks with nonnegative weights, their weighted overlap table cannot have diagonal entries one, entries (0,1) and (0,2) equal to (1+t)/2, and entry (1,2) equal to t² when 0<t<1, with the same entries in reverse order. In the original occupied context this excludes the displayed table for the party marks of any three distinct, tested, carried distinctions on the whole protocol’s kept records. It also applies to three Boolean lists of needed records on that same finite support.
-- source:
--   ['Theorems.Thm_APFPaper5_K1_record_tables_and_turns:134; pullbacks v39; source SHA-256 38d1144a58ac211ab5939a800f24a312157f10856ffeb5fdd016b73ec8af01e6']

import Theorems.hex_7c.hex_5d.Thm_APFPaper5_K1_Foundation_atomTable_triangle
import Definitions.hex_94.hex_23.Def_APFK1_FiniteRecordScore
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open APFOccupantScore.APFPaper5.K1
universe uW

theorem APFPaper5.K1.Foundation.no_record_ledger_has_turnTable {W : Type uW} [Fintype W] (w : W → ℝ) (hw : ∀ a, 0 ≤ w a)
    (mark : Fin 3 → W → Bool) (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    ¬ ∀ i j, atomTable w mark i j = ((fun (x : ℝ) => fun i j => if i = j then 1 else if i = 0 ∨ j = 0 then (1 + x) / 2 else x * x) : ℝ → Fin 3 → Fin 3 → ℝ) x i j := by sorry
