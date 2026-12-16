-- Prove2me | Theorems.hex_bc.hex_00.Thm_QSampVerif_TriorthogonalCCZ_cczTreeNode_card
-- name    : QSampVerif.TriorthogonalCCZ.cczTreeNode_card
-- status  : Proved
-- author  : @ethanlee515
-- created : 2026-12-16T15:54:50.548077+00:00
-- url     : https://prove2.me/theorems/bc007858-dc39-56d9-ad46-2ea1a2e6cbe9
-- title:
--   Cardinality of the internal address space of the CCZ distillation tree
-- statement:
--   In the complete 14-ary distillation tree of depth $d$, the number of internal addresses $(h,i)$ with $h<d$ and $i<14^h$ is $\lfloor(14^d-1)/13\rfloor$. The address space is empty for $d=0$. This matches the public count of distillation blocks.
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeTreeOrder.lean#L176-L178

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
import Theorems.hex_c9.hex_f1.Thm_QSampVerif_TriorthogonalCCZ_cczTreeNodeOrder_length

set_option autoImplicit false
open QSampVerif.TriorthogonalCCZ

theorem QSampVerif.TriorthogonalCCZ.cczTreeNode_card (depth : ℕ) : Fintype.card (CCZTreeNode depth) = (14^depth-1)/13 := by sorry
