-- Prove2me | Theorems.hex_d6.hex_02.Thm_Helfgott_sum_arcs_eq_integral_Farc_book
-- name    : Helfgott.sum_arcs_eq_integral_Farc_book
-- status  : Disproved
-- author  : @Barry_Wu
-- created : 2026-12-08T07:16:50.265275+00:00
-- url     : https://prove2.me/theorems/d602f97e-5be7-5dab-9069-a80399e40298
-- title:
--   Arc integrals sum to the integral of the pointwise arc mass Farc
-- statement:
--   With $0<x,0<\delta_0,0<R$ and coefficients $a_n$, the sum over all admissible moduli $q\in Q(R)$ and reduced residues $b\bmod q$ of the integrals $\int_{|\alpha-b/q|<w_q}\|S(\alpha)\|^2\,d\alpha$ equals the integral over $|\beta|<\delta_0R/x$ of $F_R(\beta)=\sum_{q\in Q(R),\,|\beta|<w_q}\sum_{b\bmod q}^{*}\|S(b/q+\beta)\|^2$.
-- source:
--   TernaryGoldbach/MinorArcs/LargeSieveProof.lean: sum_arcs_eq_integral_Farc

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_1a.hex_0c.Def_Helfgott_LargeSieveArcs
import Definitions.hex_a9.hex_00.Def_Helfgott_LargeSieveFarc
open MeasureTheory Set Finset
open scoped BigOperators

namespace Helfgott

theorem sum_arcs_eq_integral_Farc_book {δ₀ R x : ℝ} (hx : 0 < x) (hδ₀ : 0 < δ₀) (hR : 0 < R)
    {a : ℕ → ℂ} :
    (∑ q ∈ Qset R, ∑ b ∈ Bset q, ∫ α in arc δ₀ R x q b, ‖expSum a α‖ ^ 2)
      = ∫ β in Ioo (-(δ₀ * R / x)) (δ₀ * R / x), Farc a δ₀ R x β := by sorry

end Helfgott
