-- Prove2me | Theorems.hex_ca.hex_16.Thm_Helfgott_etaTwo_expSum_le_trivial_book
-- name    : Helfgott.etaTwo_expSum_le_trivial_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T16:14:49.625787+00:00
-- url     : https://prove2.me/theorems/ca1653f3-5afa-5935-b2bb-edeacec17f5e
-- title:
--   Trivial bound for the eta-two exponential sum
-- statement:
--   For every $z>0$ and every $\alpha$ on the circle, $\|S_{\eta_2}(\alpha,z)\|\le 17z$, where $S_\eta(\alpha,z)=\sum_n\Lambda(n)\eta(n/z)e(n\alpha)$. Since $\eta_2$ vanishes above $1$, only $n\le z$ contribute; on that range $|\eta_2|\le 2$ and $\sum_{n\le z}\Lambda(n)\le 2z$, giving the constant $17$ with room to spare. This is the crude bound used on the small scales $0<w<w_0$ where no level-wise information is available.
-- source:
--   calr3/ternary-goldbach, MinorArcs/Prop1123.lean (norm_S_eta2_le_trivial)

import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem etaTwo_expSum_le_trivial_book (z : ℝ) (hz : 0 < z) (α : AddCircle (1 : ℝ)) :
    ‖coordinatedExpSum etaTwo z α‖ ≤ 17 * z := by sorry

end Helfgott
