-- Prove2me | Theorems.hex_d3.hex_01.Thm_SquareMaximality_StrictRectangularAreaPenalty_bound
-- name    : SquareMaximality.StrictRectangularAreaPenalty.bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:01:53.78519+00:00
-- url     : https://prove2.me/theorems/d301bfbf-19b2-5c40-9dda-8df89a50ff9d
-- title:
--   Strict Rectangular Area Penalty: bound
-- statement:
--   The ordered-side strict estimate likewise applies in either orientation.  Swapping the
--   sides preserves the condition that the rectangle is not the original square.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Penalties.lean#L52-L65
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Penalties.lean#L52-L65

import Definitions.hex_f8.hex_39.Def_SquareMaximality_Normalization
import Definitions.hex_77.hex_ca.Def_SquareMaximality_Constants
import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality

theorem SquareMaximality.StrictRectangularAreaPenalty.bound
    {κ : ℝ} (h : StrictRectangularAreaPenalty κ)
    ⦃n r s : ℕ⦄ (hn : 0 < n) (hr : 0 < r) (hs : 0 < s)
    (harea : n ^ 2 ≤ r * s) (hne : (r, s) ≠ (n, n)) :
    Real.log (tauRect r s : ℝ) - Real.log (tauRect n n : ℝ)
      < κ * ((r * s - n ^ 2 : ℕ) : ℝ) := by sorry
