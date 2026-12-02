-- Prove2me | Theorems.hex_75.hex_7c.Thm_SquareMaximality_RectangularAreaPenalty_bound
-- name    : SquareMaximality.RectangularAreaPenalty.bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:01:52.592735+00:00
-- url     : https://prove2.me/theorems/757ca33f-247f-520b-af5b-076bd63095fd
-- title:
--   Rectangular Area Penalty: bound
-- statement:
--   The ordered-side rectangular estimate implies the same bound for side lengths in either
--   order, by interchanging the two lattice coordinates when necessary.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Penalties.lean#L39-L48
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Penalties.lean#L39-L48

import Definitions.hex_f8.hex_39.Def_SquareMaximality_Normalization
import Definitions.hex_77.hex_ca.Def_SquareMaximality_Constants
import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality

theorem SquareMaximality.RectangularAreaPenalty.bound
    {κ : ℝ} (h : RectangularAreaPenalty κ)
    ⦃n r s : ℕ⦄ (hn : 0 < n) (hr : 0 < r) (hs : 0 < s)
    (harea : n ^ 2 ≤ r * s) :
    Real.log (tauRect r s : ℝ) - Real.log (tauRect n n : ℝ)
      ≤ κ * ((r * s - n ^ 2 : ℕ) : ℝ) := by sorry
