-- Prove2me | Theorems.hex_52.hex_b4.Thm_Helfgott_majorArcs_div_book
-- name    : Helfgott.majorArcs_div_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-07T15:42:21.824197+00:00
-- url     : https://prove2.me/theorems/52b4a360-2329-5bad-9562-55841424aff3
-- title:
--   Scaling of the major arcs
-- statement:
--   Rescaling of the major arcs: $\mathfrak M_{\delta_0,r}(x/c) = \mathfrak M_{c\delta_0,r}(x)$, since the arc radii are $\delta r/(2qx)$ and $\delta r/(qx)$ and the substitution $x \mapsto x/c$ multiplies both by $c$.
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/MinorArcs/OffArcs.lean:111 majorArcs_div

import Mathlib
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Definitions.hex_ef.hex_bb.Def_Helfgott_WeightedCounting
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
open MeasureTheory Set Finset
open scoped BigOperators

namespace Helfgott

theorem majorArcs_div_book (δ₀ : ℝ) (r : ℕ) (x c : ℝ) :
    majorArcs δ₀ r (x / c) = majorArcs (δ₀ * c) r x := by sorry

end Helfgott
