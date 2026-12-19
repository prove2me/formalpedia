-- Prove2me | Theorems.hex_b8.hex_d1.Thm_CarbonPricingTraffic_section_5_parallel_affine_travel_time_quadratic
-- name    : CarbonPricingTraffic.section_5_parallel_affine_travel_time_quadratic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:40:06.799677+00:00
-- url     : https://prove2.me/theorems/b8d1bc75-8a12-5b13-9bbb-7c35b55bb479
-- title:
--   Parallel affine roads: travel time is a convex quadratic in the price on a fixed support
-- statement:
--   On a price interval where the set of used roads is fixed (an edge state of Section 5), total travel time on parallel affine roads is a **convex quadratic** function of the price.
--
--   One commodity with demand $D>0$ chooses among $n+1$ parallel roads $p$. Road $p$ has travel time $a_pz+b_p$ at load $z$, with $a_p>0$, and constant emission factor $g_p$; the priced cost is $a_px_p+b_p+\lambda g_p$. Let $x\in\mathrm{WE}(\lambda)$ and $x'\in\mathrm{WE}(\lambda')$ use the same set of roads $S$. Put
--   $$\bar g=\frac{\sum_{p\in S}g_p/a_p}{\sum_{p\in S}1/a_p},\qquad V=\sum_{p\in S}\frac{(g_p-\bar g)^2}{a_p}\ \ge 0,\qquad \beta=\sum_{p\in S}\frac{b_p\,(g_p-\bar g)}{a_p}.$$
--   Then the total travel time $T(x)=\sum_p(a_px_p+b_p)\,x_p$ satisfies
--   $$T(x')=T(x)+(\lambda'-\lambda)\,(2\lambda V+\beta)+(\lambda'-\lambda)^2\,V .$$
--
--   The emission curve is affine with slope $-V$ on such an interval. The travel-time curve has constant second derivative $2V\ge0$ there, so it is convex on every edge-state interval. The concave travel-time curves observed in Section 6.2 can therefore only arise from changes of the edge state, i.e. roads entering or leaving the support, or from network structure beyond parallel roads.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 5, pp. 28-30 (Lemma 5.3, Lemma 5.4, interpolation (14)); Section 6.2, p. 36 (shape of the total-travel-time curve)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **On a fixed support, total travel time on parallel affine roads is a convex quadratic in the
price** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Section 5, pp. 28–30: Lemmas 5.3, 5.4 and the interpolation (14); Section 6.2,
p. 36: "the total travel time usually exhibits a concave, monotonically increasing curve"). One
commodity with demand `D > 0` chooses among `n + 1` parallel roads with affine travel times
`a_p z + b_p` (`a_p > 0`) and constant emission factors `g_p`. Let `x ∈ WE(λ)` and `x' ∈ WE(λ')` be
equilibria with the same set `S` of used roads, let `ḡ = (∑_{p∈S} g_p/a_p) / (∑_{p∈S} 1/a_p)`,
`V = ∑_{p∈S} (g_p − ḡ)²/a_p ≥ 0` and `β = ∑_{p∈S} b_p (g_p − ḡ)/a_p`. Then the total travel time
`T(x) = ∑_p τ_p(x) x_p` satisfies
`T(x') = T(x) + (λ' − λ)(2λV + β) + (λ' − λ)² V`. -/
theorem section_5_parallel_affine_travel_time_quadratic (n : ℕ) (D : ℝ) (hD : 0 < D) :
    let N : Inst := { I := Unit, P := fun _ => Fin (n + 1), d := fun _ => D, d_pos := fun _ => hD }
    ∀ (a b g0 : N.Path → ℝ), (∀ p, 0 < a p) →
    let τ : N.Flow → N.Flow := fun x p => a p * x p + b p
    ∀ (S : Finset N.Path) (l l' : ℝ) (x x' : N.Flow),
      x ∈ N.WE1 τ g0 l → x' ∈ N.WE1 τ g0 l' →
      (∀ p, p ∈ S ↔ 0 < x p) → (∀ p, p ∈ S ↔ 0 < x' p) →
      let gbar := (∑ p ∈ S, g0 p / a p) / ∑ p ∈ S, 1 / a p
      let V := ∑ p ∈ S, (g0 p - gbar) ^ 2 / a p
      let β := ∑ p ∈ S, b p * (g0 p - gbar) / a p
      0 ≤ V ∧
      ∑ p, τ x' p * x' p = ∑ p, τ x p * x p + (l' - l) * (2 * l * V + β) + (l' - l) ^ 2 * V := by sorry

end CarbonPricingTraffic
