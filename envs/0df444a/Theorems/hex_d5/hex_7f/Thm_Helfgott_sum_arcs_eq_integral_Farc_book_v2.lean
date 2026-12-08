-- Prove2me | Theorems.hex_d5.hex_7f.Thm_Helfgott_sum_arcs_eq_integral_Farc_book_v2
-- name    : Helfgott.sum_arcs_eq_integral_Farc_book_v2
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T07:19:06.117274+00:00
-- url     : https://prove2.me/theorems/d57f4784-81fd-5e47-8cf8-b8a9885c1ede
-- title:
--   Arc integrals sum to the integral of the pointwise arc mass Farc (small-radius form)
-- statement:
--   Assume $0<x$, $0<\delta_0$, $0<R$ and $\delta_0R\le x/2$ (so every arc radius $w_q=\delta_0R/(\widetilde q x)$ is at most $1/2$), and let $\sum|a_n|<\infty$. Then the sum over $q\in Q(R)$ and reduced residues $b\bmod q$ of $\int_{|\alpha-b/q|<w_q}\|S(\alpha)\|^2d\alpha$ equals $\int_{|\beta|<\delta_0R/x}F_R(\beta)\,d\beta$, where $F_R(\beta)=\sum_{q\in Q(R)}\!\mathbf 1_{|\beta|<w_q}\sum_{b\bmod q}^{*}\|S(b/q+\beta)\|^2$.
-- source:
--   TernaryGoldbach/MinorArcs/LargeSieveProof.lean: sum_arcs_eq_integral_Farc

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_1a.hex_0c.Def_Helfgott_LargeSieveArcs
import Definitions.hex_a9.hex_00.Def_Helfgott_LargeSieveFarc
open MeasureTheory Set Finset
open scoped BigOperators

namespace Helfgott

theorem sum_arcs_eq_integral_Farc_book_v2 {δ₀ R x : ℝ} (hx : 0 < x) (hδ₀ : 0 < δ₀) (hR : 0 < R)
    (hsmall : δ₀ * R ≤ x / 2) {a : ℕ → ℂ} (ha : Summable fun n => ‖a n‖) :
    (∑ q ∈ Qset R, ∑ b ∈ Bset q, ∫ α in arc δ₀ R x q b, ‖expSum a α‖ ^ 2)
      = ∫ β in Ioo (-(δ₀ * R / x)) (δ₀ * R / x), Farc a δ₀ R x β := by sorry

end Helfgott
