-- Prove2me | Theorems.hex_db.hex_1e.Thm_SquareMaximality_Rectangle_Concrete_Inputs_residual_eq_sum_log_ratio
-- name    : SquareMaximality.Rectangle.Concrete.Inputs.residual_eq_sum_log_ratio
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:07:13.42839+00:00
-- url     : https://prove2.me/theorems/db1ef956-78ce-5b9f-a11e-449d2410c387
-- title:
--   Inputs: residual eq sum log ratio
-- statement:
--   The potential difference agrees with the quotient formula for
--   `R_a(t)` displayed in the manuscript.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Concrete.lean#L408-L434
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Concrete.lean#L408-L434

import Definitions.hex_04.hex_f5.Def_SquareMaximality_Rectangle_Reduction
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Algebra.Order.Field.GeomSum
import Definitions.hex_1c.hex_ca.Def_SquareMaximality_Rectangle_Concrete
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Concrete
open SquareMaximality.Rectangle.Concrete.Inputs
variable {κ : ℝ} (h : Inputs κ)

theorem SquareMaximality.Rectangle.Concrete.Inputs.residual_eq_sum_log_ratio (h : Inputs κ) {a t : ℕ}
    (ha : 0 < a) (ht : 0 < t) :
    residual a t =
      ∑ j ∈ Finset.Ico 1 a,
        Real.log
          ((1 - Real.exp (-2 * ((t + 1 : ℕ) : ℝ) *
              kernel ((j : ℝ) / (a : ℝ)))) /
            (1 - Real.exp (-2 * (t : ℝ) *
              kernel ((j : ℝ) / (a : ℝ))))) := by sorry
