-- Prove2me | Theorems.hex_d1.hex_0e.Thm_FractionalTorusHeatTrace_time_fractional_mittag_leffler_scale_split
-- name    : FractionalTorusHeatTrace.time_fractional_mittag_leffler_scale_split
-- status  : Proved
-- author  : @Shiv__0
-- created : 2026-12-01T08:17:12.251736+00:00
-- url     : https://prove2.me/theorems/d10e4da6-5536-5404-9eb8-419c76e790cc
-- title:
--   Trace-class $K$-subtracted Mittag-Leffler trace and Mainardi-Wright scale-split bound
-- statement:
--   Let $d \ge 1$, let $\Lambda \subset \mathbb{R}^d$ be a discrete full-rank $\mathbb{Z}$-lattice, and let $\alpha \in (0, 2]$, $\beta \in (0, 1)$, and $K = \lfloor d/\alpha \rfloor$. Then for every $t > 0$, the $K$-subtracted Mittag–Leffler series
--
--   $$\mathcal{Z}_{\Lambda,\alpha,\beta}^{(K)}(t) = \sum_{k \in \Lambda^* \setminus \{0\}} \left[E_{\beta,1}\!\left(-t^\beta(2\pi\|k\|)^\alpha\right) - \sum_{j=1}^K \frac{(-1)^{j-1}}{\Gamma(1 - \beta j)}\left(t^\beta(2\pi\|k\|)^\alpha\right)^{-j}\right]$$
--
--   is absolutely summable (strictly trace-class), admits the Mainardi–Wright integral representation $\int_0^\infty R_{\beta,K}(r)(\mathcal{Z}_{\Lambda,\alpha}(r t^\beta) - 1)\,dr$, satisfies the uniform trace-norm bound $\le C_1 t^{-\beta(K+1)}\zeta_{\Lambda^*}(\alpha(K+1))$, and satisfies for every $r_0 > 0$ the scale-split bound
--
--   $$\left|\mathcal{Z}_{\Lambda,\alpha,\beta}^{(K)}(t)\right| \le C_2\left(r_0^{K+1} + t^{-\beta d/\alpha} r_0^{K+1-d/\alpha}\right) + \int_{[r_0,\infty)} |R_{\beta,K}(r)|\,\bigl(\mathcal{Z}_{\Lambda,\alpha}(r t^\beta) - 1\bigr)\,dr.$$
--
--   This extends the spectral-splitting framework to Caputo time-fractional evolution operators whose unsubtracted traces diverge when $\alpha \le d$.
--
--   **Formalization Note** Uses `FractionalCalc.mittagLeffler β 1` for $E_{\beta,1}$ and `Nat.floor ((d : ℝ) / α)` for $K$.
-- source:
--   Open Problem target (Part 5); Mainardi 2020 (arXiv:2003.12385)

import Definitions.hex_e6.hex_c2.Def_FractionalTorusHeatTrace_Resurgence

set_option autoImplicit false

open MeasureTheory

namespace FractionalTorusHeatTrace

theorem time_fractional_mittag_leffler_scale_split
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (α β : ℝ) (hα0 : 0 < α) (hα2 : α ≤ 2) (hβ0 : 0 < β) (hβ1 : β < 1) :
    let K := Nat.floor ((d : ℝ) / α)
    (∀ t : ℝ, 0 < t →
      Summable (fun k : { k : dualLattice Λ // (k : EuclideanSpace ℝ (Fin d)) ≠ 0 } =>
        |mittagLefflerSubtractedTerm β α t K ‖(k : EuclideanSpace ℝ (Fin d))‖|)) ∧
    (∀ t : ℝ, 0 < t →
      IntegrableOn (fun r : ℝ =>
        mainardiWrightRemainder β K r * (fractionalHeatTrace Λ α (r * t ^ β) - 1))
        (Set.Ioi 0) volume ∧
      mittagLefflerSubtractedTrace Λ α β t =
        ∫ r in Set.Ioi 0,
          mainardiWrightRemainder β K r * (fractionalHeatTrace Λ α (r * t ^ β) - 1) ∂volume) ∧
    (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      (∀ t : ℝ, 0 < t →
        ∑' k : { k : dualLattice Λ // (k : EuclideanSpace ℝ (Fin d)) ≠ 0 },
          |mittagLefflerSubtractedTerm β α t K ‖(k : EuclideanSpace ℝ (Fin d))‖| ≤
          C₁ * t ^ (-β * ((K : ℝ) + 1)) * epsteinZeta (dualLattice Λ) (α * ((K : ℝ) + 1))) ∧
      (∀ (t r₀ : ℝ), 0 < t → 0 < r₀ →
        |mittagLefflerSubtractedTrace Λ α β t| ≤
          C₂ * (r₀ ^ (K + 1 : ℕ) + t ^ (-β * ((d : ℝ) / α)) * r₀ ^ ((K : ℝ) + 1 - (d : ℝ) / α)) +
          ∫ r in Set.Ici r₀,
            |mainardiWrightRemainder β K r| * (fractionalHeatTrace Λ α (r * t ^ β) - 1) ∂volume)) := by sorry

end FractionalTorusHeatTrace
