-- Prove2me | Theorems.hex_b6.hex_5a.Thm_SquareMaximality_Rectangle_AnalyticInputs_log_increment
-- name    : SquareMaximality.Rectangle.AnalyticInputs.log_increment
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:05:17.23331+00:00
-- url     : https://prove2.me/theorems/b65af09b-1efe-52e8-9d7c-a5854a44e241
-- title:
--   Analytic Inputs: log increment
-- statement:
--   The actual tree-count increment, obtained by composing the supplied
--   Matrix--Tree/product identity with the hyperbolic increment formula.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Reduction.lean#L74-L80
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Reduction.lean#L74-L80

import Definitions.hex_a0.hex_a4.Def_SquareMaximality_Penalties
import Definitions.hex_04.hex_f5.Def_SquareMaximality_Rectangle_Reduction
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle
open SquareMaximality.Rectangle.AnalyticInputs
variable {κ : ℝ} (h : AnalyticInputs κ)

theorem SquareMaximality.Rectangle.AnalyticInputs.log_increment {a t : ℕ} (ha : 0 < a) (ht : 0 < t) :
    Real.log (tauRect a (t + 1) : ℝ) - Real.log (tauRect a t : ℝ) =
      h.C a + h.residual a t := by sorry
