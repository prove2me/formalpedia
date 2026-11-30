-- Prove2me | Theorems.hex_95.hex_86.Thm_SZ_Slice_irrational_sq
-- name    : SZ.Slice.irrational_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T01:17:11.637313+00:00
-- url     : https://prove2.me/theorems/9586eb5b-92dc-414f-ae4e-bcc2b983d78e
-- title:
--   Slice: irrational sq
-- statement:
--   The Slice construction uses the irrational sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/rwst/Square-Roots/blob/e3184902f13967b9f20f37244b3d1c30610ca846/SZ/Slice.lean#L139-L140
-- source:
--   https://github.com/rwst/Square-Roots/blob/e3184902f13967b9f20f37244b3d1c30610ca846/SZ/Slice.lean#L139-L140

import Definitions.hex_87.hex_e1.Def_SZ_Defs
import Definitions.hex_39.hex_a8.Def_SZ_DigitParity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Definitions.hex_d1.hex_28.Def_SZ_Slice
set_option autoImplicit false
open SZ
open Filter Topology
open SZ.Slice
variable (S : Slice)

theorem SZ.Slice.irrational_sq : Irrational S.sq := by sorry
