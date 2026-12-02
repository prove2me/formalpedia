-- Prove2me | Theorems.hex_81.hex_bd.Thm_SquareMaximality_Rectangle_AnalyticInputs_rectangle_extension_le
-- name    : SquareMaximality.Rectangle.AnalyticInputs.rectangle_extension_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:05:44.385978+00:00
-- url     : https://prove2.me/theorems/81bd5ebb-aa4c-5b65-9d2a-0a8e51c5e869
-- title:
--   Analytic Inputs: rectangle extension le
-- statement:
--   Non-strict rectangle extension, including the zero-length case `s = r`.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Reduction.lean#L292-L298
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Reduction.lean#L292-L298

import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
import Definitions.hex_04.hex_f5.Def_SquareMaximality_Rectangle_Reduction
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle
open SquareMaximality.Rectangle.AnalyticInputs
variable {κ : ℝ} (h : AnalyticInputs κ)

theorem SquareMaximality.Rectangle.AnalyticInputs.rectangle_extension_le (h : AnalyticInputs κ) {r s : ℕ}
    (hr : 0 < r) (hrs : r ≤ s) :
    Real.log (tauRect r s : ℝ) - Real.log (tauRect r r : ℝ) ≤
      κ * (r : ℝ) * ((s - r : ℕ) : ℝ) := by sorry
