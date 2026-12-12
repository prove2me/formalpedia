-- Prove2me | Theorems.hex_7d.hex_77.Thm_Helfgott_arc_integral_eq_interval_book
-- name    : Helfgott.arc_integral_eq_interval_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T07:46:53.359036+00:00
-- url     : https://prove2.me/theorems/7d7785ea-beb3-502b-86c8-43f07e175e93
-- title:
--   Integral over an arc equals an integral over the real interval of half-width w_q
-- statement:
--   Let $0<\delta_0$, $0<R$, $0<x$ and $\delta_0R\le x/2$, so that every half-width $w_q=\delta_0R/(\widetilde q x)$ is at most $1/2$. Let $\sum|a_n|<\infty$ and let $\|S(\alpha)\|^2$ be integrable on the circle. Then for every $q\ge1$ and residue $b$,
--
--   $$\int_{|\alpha-b/q|<w_q}\|S(\alpha)\|^2\,d\alpha=\int_{-w_q}^{w_q}\bigl\|S\bigl(b/q+\gamma\bigr)\bigr\|^2\,d\gamma .$$
--
--   The right-hand integral is taken over a real interval, so that later the contributions of all pairs $(q,b)$ can be expanded against $F_R$.
-- source:
--   TernaryGoldbach/MinorArcs/LargeSieveProof.lean: setIntegral_Ioo_translate, sum_arcs_eq_integral_Farc

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_1a.hex_0c.Def_Helfgott_LargeSieveArcs
import Definitions.hex_a9.hex_00.Def_Helfgott_LargeSieveFarc
open MeasureTheory Set Finset
open scoped BigOperators

namespace Helfgott

theorem arc_integral_eq_interval_book {δ₀ R x : ℝ} (hδ₀ : 0 < δ₀) (hR : 0 < R) (hx : 0 < x)
    (hsmall : δ₀ * R ≤ x / 2) {a : ℕ → ℂ}
    (hf : Integrable (fun α : AddCircle (1 : ℝ) => ‖expSum a α‖ ^ 2))
    {q b : ℕ} (hq : 1 ≤ q) :
    ∫ α in arc δ₀ R x q b, ‖expSum a α‖ ^ 2
      = ∫ γ in Ioo (-(wrad δ₀ R x q)) (wrad δ₀ R x q),
          ‖expSum a ((((((b : ℝ) / q) + γ : ℝ))) : AddCircle (1 : ℝ))‖ ^ 2 := by sorry

end Helfgott
