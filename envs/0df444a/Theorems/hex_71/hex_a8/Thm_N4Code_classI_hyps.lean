-- Prove2me | Theorems.hex_71.hex_a8.Thm_N4Code_classI_hyps
-- name    : N4Code.classI_hyps
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T19:58:13.456709+00:00
-- url     : https://prove2.me/theorems/71a881e7-987d-41e7-89f3-2ae03f9cd2d0
-- title:
--   N4 Code: class I hyps
-- statement:
--   Unpack `ClassI C` into the type/parity/blocklength hypotheses needed by the
--   α³/α⁵ machinery.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L2258-L2288
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L2258-L2288

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.classI_hyps {n : ℕ} (C : Code n) (h : ClassI C) :
    (∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6) ∧
    (Even (count C 5) ↔ Even (count C 6)) ∧
    (Even (count C 3) ↔ Even (count C 6)) ∧
    (Even (count C 5) ↔ Even (count C 3)) ∧
    totalCounts C {1, 3, 5, 6} = n := by sorry
