-- Prove2me | Theorems.hex_a5.hex_78.Thm_SquareMaximality_Boundary_mem_rectangleWindow
-- name    : SquareMaximality.Boundary.mem_rectangleWindow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:08:43.855633+00:00
-- url     : https://prove2.me/theorems/a578c313-14bc-5ff6-95f0-6a86174c53e3
-- title:
--   Boundary: mem rectangle Window
-- statement:
--   The Boundary construction uses the mem rectangle Window property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Windows2D.lean#L72-L76
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Windows2D.lean#L72-L76

import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows

theorem SquareMaximality.Boundary.mem_rectangleWindow {x y p q : ℕ} {z : LatticePoint} :
    z ∈ rectangleWindow x y p q ↔
      x ≤ z.1 ∧ z.1 ≤ x + p ∧ y ≤ z.2 ∧ z.2 ≤ y + q := by sorry
