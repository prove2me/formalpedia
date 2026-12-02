-- Prove2me | Theorems.hex_a4.hex_93.Thm_SquareMaximality_Rectangle_Kernel_kernel_one
-- name    : SquareMaximality.Rectangle.Kernel.kernel_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T12:56:49.189295+00:00
-- url     : https://prove2.me/theorems/a493a4a1-bf41-5b60-8a8c-99047a343d7e
-- title:
--   Kernel: kernel one
-- statement:
--   The Kernel construction uses the kernel one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Kernel.lean#L28-L37
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Kernel.lean#L28-L37

import Definitions.hex_1c.hex_ca.Def_SquareMaximality_Rectangle_Concrete
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Definitions.hex_86.hex_e2.Def_SquareMaximality_Rectangle_Kernel
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Kernel
open Set
open Concrete

theorem SquareMaximality.Rectangle.Kernel.kernel_one : kernel 1 = 2 * alpha := by sorry
