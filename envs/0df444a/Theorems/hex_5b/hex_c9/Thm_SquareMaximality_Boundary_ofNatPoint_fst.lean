-- Prove2me | Theorems.hex_5b.hex_c9.Thm_SquareMaximality_Boundary_ofNatPoint_fst
-- name    : SquareMaximality.Boundary.ofNatPoint_fst
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:12:08.926762+00:00
-- url     : https://prove2.me/theorems/5bc9398a-c9bc-580c-be48-0bfd4af1cc14
-- title:
--   Boundary: of Nat Point fst
-- statement:
--   The Boundary construction uses the of Nat Point fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Encoding.lean#L23-L23
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Encoding.lean#L23-L23

import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
import Definitions.hex_cf.hex_89.Def_SquareMaximality_Boundary_Degenerate
import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary

theorem SquareMaximality.Boundary.ofNatPoint_fst (z : LatticePoint) : (ofNatPoint z).1 = (z.1 : ℤ) := by sorry

attribute [defeq] SquareMaximality.Boundary.ofNatPoint_fst
