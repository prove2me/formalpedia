-- Prove2me | Theorems.hex_d4.hex_e5.Thm_SquareMaximality_Boundary_window_injection_inequality
-- name    : SquareMaximality.Boundary.window_injection_inequality
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:09:12.912615+00:00
-- url     : https://prove2.me/theorems/d4e5fb3e-7167-511a-9861-07d600401f26
-- title:
--   Boundary: window injection inequality
-- statement:
--   Equation `window-injection`: the injection implies the required component bound.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Windows2D.lean#L260-L270
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Windows2D.lean#L260-L270

import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows

theorem SquareMaximality.Boundary.window_injection_inequality (R S p : ℕ) (V : Finset LatticePoint)
    (hinj : SlidingWindowInjection R S p V) :
    (∑ x ∈ validWindowStarts R p,
        (internalRunStarts S (horizontalSection R S p V x)).card) ≤
      verticalInternalRunCount R S V := by sorry
