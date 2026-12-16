-- Prove2me | Theorems.hex_7d.hex_5c.Thm_QSampVerif_TriorthogonalCCZ_cczTreeNodeOrder_nodup
-- name    : QSampVerif.TriorthogonalCCZ.cczTreeNodeOrder_nodup
-- status  : Proved
-- author  : @ethanlee515
-- created : 2026-12-16T15:30:23.257651+00:00
-- url     : https://prove2.me/theorems/7d5c6260-f432-512e-9351-cbb142e395e8
-- title:
--   Uniqueness of internal CCZ tree addresses in the schedule
-- statement:
--   For every depth $d$, the bottom-up internal-node schedule of the complete 14-ary CCZ distillation tree lists each address at most once. At level $h<d$, an address is a word of length $h$ over the 14 child positions.
--
--   This property lets downstream proofs use a schedule position as an unambiguous address for an internal distillation block.
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeTreeOrder.lean#L67-L75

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

set_option autoImplicit false
open QSampVerif.TriorthogonalCCZ

theorem QSampVerif.TriorthogonalCCZ.cczTreeNodeOrder_nodup (depth : ℕ) : (cczTreeNodeOrder depth).Nodup := by sorry
