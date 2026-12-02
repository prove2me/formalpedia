-- Prove2me | Theorems.hex_71.hex_aa.Thm_SquareMaximality_Rectangle_Kernel_kernel_le_two_alpha
-- name    : SquareMaximality.Rectangle.Kernel.kernel_le_two_alpha
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T12:57:04.62528+00:00
-- url     : https://prove2.me/theorems/71aa43a2-e6af-552e-af3f-3893a0c831b7
-- title:
--   Kernel: kernel le two alpha
-- statement:
--   The Kernel construction uses the kernel le two alpha property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Kernel.lean#L165-L168
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Kernel.lean#L165-L168

import Definitions.hex_1c.hex_ca.Def_SquareMaximality_Rectangle_Concrete
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Definitions.hex_86.hex_e2.Def_SquareMaximality_Rectangle_Kernel
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Kernel
open Set
open Concrete

theorem SquareMaximality.Rectangle.Kernel.kernel_le_two_alpha {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    kernel x ≤ 2 * alpha := by sorry
