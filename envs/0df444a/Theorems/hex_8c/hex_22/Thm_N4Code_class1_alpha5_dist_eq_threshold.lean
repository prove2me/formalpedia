-- Prove2me | Theorems.hex_8c.hex_22.Thm_N4Code_class1_alpha5_dist_eq_threshold
-- name    : N4Code.class1_alpha5_dist_eq_threshold
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:29:10.716807+00:00
-- url     : https://prove2.me/theorems/8c22576f-5b37-46ec-b025-c6fb1d7bcfe1
-- title:
--   N4 Code: class1 alpha5 dist eq threshold
-- statement:
--   With |3| = 0 every Y5 word lies at distance (n−1)/2 (paper eq. 5yc1):
--   the Y5 equations force d₂ = d₃+1, so d_C = d₃ = (|1|+|5|+|6|−1)/2.
--
--   Source: https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3622-L3672
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean#L3622-L3672

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

theorem N4Code.class1_alpha5_dist_eq_threshold {n : ℕ} (C : Code n) (t : Fin n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (hcol : C t = col1) (h3 : count C 3 = 0)
    (htotal : totalCounts C {1, 3, 5, 6} = n) (y : Word n) (hy : Y5 C t y) :
    dCode C y = (n - 1) / 2 := by sorry
