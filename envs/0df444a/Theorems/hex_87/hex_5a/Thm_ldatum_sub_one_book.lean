-- Prove2me | Theorems.hex_87.hex_5a.Thm_ldatum_sub_one_book
-- name    : ldatum_sub_one_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-10T00:37:21.689673+00:00
-- url     : https://prove2.me/theorems/875aa355-87f8-5dc2-9ffd-7bebf70d6b9c
-- statement:
--   The function s ↦ s − 1 satisfies the LDatum analytic-input structure with growth datum B₁(T) = |T| + 13, D = 0 and right-line constant CR = 2. All fields (differentiability, Jensen-type bounds on the disc, growth monotonicity, log-growth, zero-freeness in the strip −1 < re s < 0 and on re s > 1, and the bound ‖(s−1)'/(s−1)‖ ≤ 2 on re = 3/2) are elementary computations.

import Mathlib
import Definitions.hex_7b.hex_bf.Def_Helfgott_Datum

open Complex Metric
open scoped Real

theorem ldatum_sub_one_book :
    Helfgott.LDatum (fun s : ℂ => s - 1) (fun T : ℝ => |T| + 13) 0 2 := by
  sorry
