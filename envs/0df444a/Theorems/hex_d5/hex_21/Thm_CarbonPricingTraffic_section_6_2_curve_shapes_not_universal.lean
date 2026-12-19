-- Prove2me | Theorems.hex_d5.hex_21.Thm_CarbonPricingTraffic_section_6_2_curve_shapes_not_universal
-- name    : CarbonPricingTraffic.section_6_2_curve_shapes_not_universal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:24:04.023942+00:00
-- url     : https://prove2.me/theorems/d521985f-a2d3-5ce0-96c6-49e17725897d
-- title:
--   Emission curves need not be convex, travel-time curves need not be concave
-- statement:
--   In the computational study of Section 6.2, the total emission $\Gamma(t)=G(x(t))$ is a **convex** function of the carbon price $t$ and the total travel time $\Theta(t)=T(x(t))$ is **concave**, on all the real-world networks considered. This theorem shows that neither shape holds in general, even for affine, strictly increasing costs.
--
--   A single commodity with demand $1$ chooses between two parallel roads:
--
--   1. a **polluting** road with travel time $z$ at load $z$ and emission factor $1$;
--   2. a **clean** road with travel time $z+2$ at load $z$ and emission factor $0$.
--
--   Let $G(x)=x_1$ be the total emission and $T(x)=\sum_p\tau_p(x)\,x_p$ the total travel time, where the price itself is not counted. Then:
--
--   1. for every price $t\ge 0$, Wardrop equilibria exist, and every equilibrium $x\in\mathrm{WE}(t)$ puts
--   $$x_1=\max\Bigl\{0,\ \min\Bigl\{1,\ \tfrac{3-t}{2}\Bigr\}\Bigr\}$$
--   on the polluting road. In particular $\Gamma(0)=\Gamma(1)=1$, $\Gamma(2)=\tfrac12$, $\Gamma(t)=0$ for $t\ge3$, and $\Theta(1)=1$, $\Theta(2)=\tfrac32$, $\Theta(3)=3$;
--   2. **the emission curve is not convex.** For all $x\in\mathrm{WE}(0)$, $y\in\mathrm{WE}(1)$ and $z\in\mathrm{WE}(2)$,
--   $$\frac{G(x)+G(z)}{2}<G(y);$$
--   3. **the travel-time curve is not concave.** For all $x\in\mathrm{WE}(1)$, $y\in\mathrm{WE}(2)$ and $z\in\mathrm{WE}(3)$,
--   $$T(y)<\frac{T(x)+T(z)}{2}.$$
--
--   The emission curve stays flat while the clean road is unused, then drops at rate $\tfrac12$ once it becomes competitive. This creates a concave kink at $t=1$. On $[1,3]$ the travel time is a convex quadratic in the price. So the convex/concave shapes observed in Section 6.2 are empirical regularities of the networks studied, not consequences of the model. What does hold in general is monotonicity of the emission curve (Lemma 4.1) and its continuity for strictly increasing costs.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6.2, p. 36 (observations (a) convex total-emission curve and (b) concave total-travel-time curve)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **The convex emission curve and concave travel-time curve of Section 6.2 are not universal**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2,
Section 6.2, p. 36: "the total carbon emission curve behaves in a convex shape ... and the total
travel time usually exhibits a concave, monotonically increasing curve"). One commodity with demand
`1` chooses between a polluting road (travel time `z` at load `z`, emission `1`) and a clean road
(travel time `z + 2` at load `z`, emission `0`). For every price `t ≥ 0`, Wardrop equilibria exist
and every equilibrium sends `max 0 (min 1 ((3 - t) / 2))` on the polluting road. Consequently the
emission curve `t ↦ G(x(t))` is not convex (its value at `1` exceeds the average of its values at
`0` and `2`) and the travel-time curve `t ↦ T(x(t))` is not concave (its value at `2` is below the
average of its values at `1` and `3`), although both cost functions are affine and strictly
increasing. -/
theorem section_6_2_curve_shapes_not_universal :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip => if (ip.2 : Fin 2) = 0 then x ⟨(), 0⟩ else x ⟨(), 1⟩ + 2
    let g0 : N.Path → ℝ := fun ip => if (ip.2 : Fin 2) = 0 then 1 else 0
    let T : N.Flow → ℝ := fun x => ∑ ip, τ x ip * x ip
    (∀ t : ℝ, 0 ≤ t → (N.WE1 τ g0 t).Nonempty ∧ ∀ x ∈ N.WE1 τ g0 t,
      x ⟨(), 0⟩ = max 0 (min 1 ((3 - t) / 2))) ∧
    (∀ x ∈ N.WE1 τ g0 0, ∀ y ∈ N.WE1 τ g0 1, ∀ z ∈ N.WE1 τ g0 2,
      (N.G1 g0 x + N.G1 g0 z) / 2 < N.G1 g0 y) ∧
    (∀ x ∈ N.WE1 τ g0 1, ∀ y ∈ N.WE1 τ g0 2, ∀ z ∈ N.WE1 τ g0 3,
      T y < (T x + T z) / 2) := by sorry

end CarbonPricingTraffic
