-- Prove2me | Theorems.hex_c9.hex_f1.Thm_QSampVerif_TriorthogonalCCZ_cczTreeNodeOrder_length
-- name    : QSampVerif.TriorthogonalCCZ.cczTreeNodeOrder_length
-- status  : Proved
-- author  : @ethanlee515
-- created : 2026-12-16T15:49:29.269284+00:00
-- url     : https://prove2.me/theorems/c9f11c45-28a7-5cb0-87f8-354fc6f36e5f
-- title:
--   Length of the CCZ distillation schedule
-- statement:
--   The bottom-up schedule of the complete 14-ary distillation tree of depth $d$ has exactly $\lfloor(14^d-1)/13\rfloor$ internal blocks, for every nonnegative integer $d$. The root belongs to the schedule only when $d>0$.
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeTreeOrder.lean#L108-L112

/-
Source adapted from https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeTreeOrder.lean.
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_b1.hex_d5.Def_QSampVerif_CCZTreeAddresses
import Theorems.hex_f2.hex_7f.Thm_QSampVerif_TriorthogonalCCZ_cczTreeNodeOrder_nodes

set_option autoImplicit false
open QSampVerif.TriorthogonalCCZ

theorem QSampVerif.TriorthogonalCCZ.cczTreeNodeOrder_length (depth : ℕ) :
    (cczTreeNodeOrder depth).length = (14^depth-1)/13 := by sorry
