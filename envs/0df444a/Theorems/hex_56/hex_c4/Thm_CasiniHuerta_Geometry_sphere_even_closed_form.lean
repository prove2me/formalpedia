-- Prove2me | Theorems.hex_56.hex_c4.Thm_CasiniHuerta_Geometry_sphere_even_closed_form
-- name    : CasiniHuerta.Geometry.sphere_even_closed_form
-- status  : Open
-- author  : @naimengye
-- created : 2026-11-25T18:32:41.53891+00:00
-- url     : https://prove2.me/theorems/56c45f7d-d8a1-5eb5-bae2-c98e50dbc5d5
-- title:
--   Eq. (41) — closed form in even dimensions with the polynomials $P_D$ of Table 1 (corrected: prefactor $x\,P_D(x)$)
-- statement:
--   For every even $D\ge4$ there is a polynomial $P_D$ of degree exactly $2D-6$, equal for $D = 4, 6, 8, 10$ to the polynomial of Table 1,
--   $$P_4 = x^2+1,\quad P_6 = 3x^6-11x^4-11x^2+3,\quad P_8 = 15x^{10}-85x^8+198x^6+198x^4-85x^2+15,$$
--   $$P_{10} = 105x^{14}-805x^{12}+2681x^{10}-5053x^8-5053x^6+2681x^4-805x^2+105,$$
--   such that for every $c\in\mathbb R$ and every $x\in(0,1)$ the sphere–annulus function of (39) is
--   $$I_{\rm sph}(x) = \frac{(-1)^{D/2}\gamma}{2^{D-3}}\log\frac{1-x}{1+x} + \frac{(-1)^{D/2}\gamma}{2^{D-4}(D-3)!!}\,\frac{x\,P_D(x)}{(1-x^2)^{D-2}}, \qquad (41)$$
--   with $\gamma = C_D V(S^{D-2})V(S^{D-3})$; moreover $x\mapsto I_{\rm sph}(x)$ is real-analytic on $(0,1)$.
--
--   The logarithm produces the logarithmic term of the sphere entropy in even dimensions, Eq. (42).
--
--   **Formalization Note** $P_D$ depends only on $D$: it is chosen before $c$ and $x$.
--
--   Differences from the source:
--   - correction: second term (−1)^{D/2} γ / (2^{D−4}(D−3)!!) · x² P_D(x) / (1 − x²)^{D−2} → (−1)^{D/2} γ / (2^{D−4}(D−3)!!) · x P_D(x) / (1 − x²)^{D−2}; reason: exactly at D = 4: x² ∫_0^π cos θ sin θ /(1 + x² − 2x cos θ)² dθ = x(1 + x²)/(1 − x²)² + ½ log((1 − x)/(1 + x)), which is (41) with x P_4; numerically, for D = 4, 6, 8, 10 at x = 0.2 and 0.7 the x P_D form matches (39) to 10⁻²⁸ (30-digit quadrature), while the printed x² form does not (D = 4, x = 0.2: printed −0.1576γ', integral 0.02296γ'); the printed form also behaves like −x as x → 0, whereas (39) is O(x^{D−1}). The log term, (42) and (46) are unaffected. No case is excluded
--   - reading: I(A, B); the non-analyticity is not present for (41) → the one-dimensional integral form I_sph(x) of (39); real-analytic on (0, 1); reason: Eq. (39) identifies the two; absence of a non-analytic transition
-- source:
--   Casini & Huerta, Remarks on the entanglement entropy for disconnected regions, arXiv:0812.1773v2 (JHEP 2009; preprint basis), p. 9 (PDF 9), Eq. (41); p. 10 (PDF 10), Table 1 and 'This non analiticity is not present for the functions (40) and (41)'

import Mathlib
import Definitions.hex_f7.hex_4f.Def_CasiniHuerta_Geometry_Sphere

open Polynomial Nat

namespace CasiniHuerta.Geometry

/-- arXiv:0812.1773v2, Eq. (41) and Table 1, pp. 9–10 (PDF 9–10), with the prefactor corrected,
and the analyticity remark, p. 10. For every even `D ≥ 4` there is a polynomial `P_D` of degree
exactly `2D - 6`, equal to the Table 1 polynomial for `D = 4, 6, 8, 10`, such that for every `c`
and every `x ∈ (0, 1)` the sphere–annulus function (39) is
`I(A, B) = (-1)^{D/2} γ / 2^{D-3} · log((1 - x)/(1 + x)) + (-1)^{D/2} γ / (2^{D-4} (D-3)!!) · x P_D(x) / (1 - x²)^{D-2}`,
with `γ = C_D V(S^{D-2}) V(S^{D-3})`; and the function is real-analytic in `x` on `(0, 1)`.

Formalization Note: the paper prints `x² P_D(x)` in the second term; with the Table 1 polynomials
the identity holds with `x P_D(x)` (see the item's differences). `P_D` is chosen before `c` and
`x`: it depends only on `D`. -/
theorem sphere_even_closed_form (D : ℕ) (hD : 4 ≤ D) (hev : Even D) :
    ∃ P : ℝ[X], P.natDegree = 2 * D - 6 ∧
      (D = 4 → P = X ^ 2 + 1) ∧
      (D = 6 → P = 3 * X ^ 6 - 11 * X ^ 4 - 11 * X ^ 2 + 3) ∧
      (D = 8 → P = 15 * X ^ 10 - 85 * X ^ 8 + 198 * X ^ 6 + 198 * X ^ 4 - 85 * X ^ 2 + 15) ∧
      (D = 10 → P = 105 * X ^ 14 - 805 * X ^ 12 + 2681 * X ^ 10 - 5053 * X ^ 8 - 5053 * X ^ 6
          + 2681 * X ^ 4 - 805 * X ^ 2 + 105) ∧
      ∀ c : ℝ,
        (∀ x ∈ Set.Ioo (0 : ℝ) 1,
          sphereMI D c x =
            (-1) ^ (D / 2) * gammaConst D c / 2 ^ (D - 3) * Real.log ((1 - x) / (1 + x)) +
              (-1) ^ (D / 2) * gammaConst D c / (2 ^ (D - 4) * ((D - 3)‼ : ℝ)) *
                (x * P.eval x) / (1 - x ^ 2) ^ (D - 2)) ∧
        AnalyticOnNhd ℝ (sphereMI D c) (Set.Ioo 0 1) := by sorry

end CasiniHuerta.Geometry
