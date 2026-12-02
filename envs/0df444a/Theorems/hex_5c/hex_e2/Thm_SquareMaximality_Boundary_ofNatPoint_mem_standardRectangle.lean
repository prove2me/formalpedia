-- Prove2me | Theorems.hex_5c.hex_e2.Thm_SquareMaximality_Boundary_ofNatPoint_mem_standardRectangle
-- name    : SquareMaximality.Boundary.ofNatPoint_mem_standardRectangle
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:12:08.898804+00:00
-- url     : https://prove2.me/theorems/5ce20da6-f6cb-5a1b-94fa-470a2edaa76f
-- title:
--   Boundary: of Nat Point mem standard Rectangle
-- statement:
--   The Boundary construction uses the of Nat Point mem standard Rectangle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Encoding.lean#L44-L46
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Encoding.lean#L44-L46

import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
import Definitions.hex_cf.hex_89.Def_SquareMaximality_Boundary_Degenerate
import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary

theorem SquareMaximality.Boundary.ofNatPoint_mem_standardRectangle {R S : ℕ} {z : LatticePoint} :
    ofNatPoint z ∈ rectangle 0 0 (R + 1) (S + 1) ↔ z.1 ≤ R ∧ z.2 ≤ S := by sorry
