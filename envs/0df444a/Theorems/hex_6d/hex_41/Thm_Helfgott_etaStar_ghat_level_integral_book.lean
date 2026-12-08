-- Prove2me | Theorems.hex_6d.hex_41.Thm_Helfgott_etaStar_ghat_level_integral_book
-- name    : Helfgott.etaStar_ghat_level_integral_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T15:53:10.368577+00:00
-- url     : https://prove2.me/theorems/6d41159e-0826-521c-847c-299fb56ba03d
-- title:
--   Integral numerics for the level-wise eta-star bound
-- statement:
--   For 0 < w0 <= 1: ∫_{w0}^{∞} max(1, 1/w) phi(w) dw + 17 ∫_0^{w0} phi(w) dw <= 1.398 + 17 w0^3/3, where phi(w) = w^2 exp(-w^2/2). This is the numerical core of the level-wise linf bound for the eta-star exponential sum (with w0 = 670/n it yields the 1.398 max(gx,hfun) + 17(670/n)^3/3 shape of ghatYbook).
-- source:
--   calr3/ternary-goldbach, MinorArcs/PhiIntegrals.lean (integral_max_inv_phi_le, integral_phi_Ioo_le), combined

import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem etaStar_ghat_level_integral_book (w₀ : ℝ) (hw₀ : 0 < w₀) (hw₀1 : w₀ ≤ 1) :
    (∫ w in Set.Ici w₀, max 1 (1 / w) * phi w) + 17 * ∫ w in Set.Ioo 0 w₀, phi w
      ≤ 1.398 + 17 * w₀ ^ 3 / 3 := by sorry

end Helfgott
