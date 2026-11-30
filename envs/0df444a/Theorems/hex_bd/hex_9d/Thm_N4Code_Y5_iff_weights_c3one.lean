-- Prove2me | Theorems.hex_bd.hex_9d.Thm_N4Code_Y5_iff_weights_c3one
-- name    : N4Code.Y5_iff_weights_c3one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T21:39:46.948155+00:00
-- url     : https://prove2.me/theorems/bd9d63c2-00df-5dc7-bfab-d16bdef50df5
-- title:
--   N4 Code: Y5 iff weights c3one
-- statement:
--   `Y5` for a `{1,3,5,6}` code with |3| = 1 and general odd |1|, in the
--   division-free form of eq. 5yc2–5yc4 (the paper's eq:12/eq:11 follow by
--   eliminating w5).
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L4690-L4827
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L4690-L4827

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.Y5_iff_weights_c3one {n : ℕ} (C : Code n) (t : Fin n) (y : Word n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (hcol : C t = col1) (h3 : count C 3 = 1)
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (hpar53 : Even (count C 5) ↔ Even (count C 3)) :
    Y5 C t y ↔ y t = true ∧
      Y5WeightCondC3one C (w_i C 3 y) (w_i C 1 y) (w_i C 5 y) (w_i C 6 y) := by sorry
