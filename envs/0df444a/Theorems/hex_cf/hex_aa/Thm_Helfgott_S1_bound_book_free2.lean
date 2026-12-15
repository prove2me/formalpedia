-- Prove2me | Theorems.hex_cf.hex_aa.Thm_Helfgott_S1_bound_book_free2
-- name    : Helfgott.S1_bound_book_free2
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-15T12:14:29.388051+00:00
-- url     : https://prove2.me/theorems/cfaa1d23-1669-5852-80e5-700b0ab4553a
-- title:
--   Helfgott.S1_bound_book (gamma-free clone)
-- statement:
--   Gamma-safe clone of S1_bound_book. The statement is unchanged; only the numerical-numerics import is replaced by the gamma-free clone, so the theorem can be imported alongside the gamma numerical module.
-- source:
--   Automated clone of Helfgott.S1_bound_book

import Mathlib
import Definitions.hex_70.hex_57.Def_V2T33_TIIDefs2_free
import Definitions.hex_f2.hex_14.Def_V2T36d_H2Bound
open Real

namespace Helfgott

/-- **[H, (5.34)]**: `S₁(U, W) ≤ (x/W) H₂(x/(WU)) + 1.27 ζ(3/2)³ x^{3/2}/(W^{3/2} U)`. -/
theorem S1_bound_book_free2 {x U W : ℝ} (hx : 0 < x) (hW : 0 < W) (hU : 1 ≤ U) :
    TernaryGoldbach.MinorArcs.S1 x U W ≤ x / W * TernaryGoldbach.MinorArcs.H2 (x / (W * U)) +
      1.27 * (riemannZeta (3 / 2)).re ^ 3 * x ^ (3 / 2 : ℝ) / (W ^ (3 / 2 : ℝ) * U) := by sorry

end Helfgott
