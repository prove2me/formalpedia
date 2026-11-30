-- Prove2me | Theorems.hex_8f.hex_6e.Thm_CasiniHuerta_Geometry_sphere_odd_closed_form
-- name    : CasiniHuerta.Geometry.sphere_odd_closed_form
-- status  : Open
-- author  : @naimengye
-- created : 2026-11-25T18:32:37.647487+00:00
-- url     : https://prove2.me/theorems/8f6e2f0c-792d-5ad8-b7d8-ac388aff5992
-- title:
--   Eq. (40) — closed form of the sphere–annulus mutual information in odd dimensions
-- statement:
--   Let $D\ge3$ be odd, $c\in\mathbb R$, $\gamma = C_D\,V(S^{D-2})V(S^{D-3})$ with $C_D = c/(2(D-1)(D-2))$, and let $I_{\rm sph}(x)$ be the right side of (39). Then for every $x\in(0,1)$
--   $$I_{\rm sph}(x) = \frac{\gamma\,\pi\,(-1)^{\frac{D+1}2}}{2^{D-3}}\ \frac{x^{D-2}\sum_{i=0}^{\frac{D-3}2}(-1)^i\binom{D-2}{i}x^{D-2-2i}}{(1-x^2)^{D-2}}, \qquad (40)$$
--   and $x\mapsto I_{\rm sph}(x)$ is real-analytic on $(0,1)$.
--
--   The analyticity contrasts with the Gross–Ooguri-type transition of the Ryu–Takayanagi ansatz, which therefore cannot be extensive.
--
--   Differences from the source:
--   - reading: I(A, B) for the ball and the exterior of the concentric sphere → the one-dimensional integral form I_sph(x) of (39); reason: Eq. (39) identifies the two; the milestone for (39) states that identity
--   - reading: the non-analyticity is not present for (40) → I_sph is real-analytic on (0, 1); reason: absence of a non-analytic transition at any x ∈ (0, 1)
-- source:
--   Casini & Huerta, Remarks on the entanglement entropy for disconnected regions, arXiv:0812.1773v2 (JHEP 2009; preprint basis), p. 9 (PDF 9), Eq. (40); p. 10 (PDF 10), 'This non analiticity is not present for the functions (40) and (41)'

import Mathlib
import Definitions.hex_f7.hex_4f.Def_CasiniHuerta_Geometry_Sphere

namespace CasiniHuerta.Geometry

/-- arXiv:0812.1773v2, Eq. (40), p. 9 (PDF 9), and the analyticity remark, p. 10. For odd `D ≥ 3`,
every `c` and every `x ∈ (0, 1)`, the sphere–annulus function (39) is
`I(A, B) = γ π (-1)^{(D+1)/2} / 2^{D-3} · x^{D-2} ∑_{i=0}^{(D-3)/2} (-1)^i C(D-2, i) x^{D-2-2i} / (1 - x²)^{D-2}`,
with `γ = C_D V(S^{D-2}) V(S^{D-3})`; in particular it is real-analytic in `x` on `(0, 1)`. -/
theorem sphere_odd_closed_form (D : ℕ) (hD : 3 ≤ D) (hodd : Odd D) (c : ℝ) :
    (∀ x ∈ Set.Ioo (0 : ℝ) 1,
      sphereMI D c x =
        gammaConst D c * Real.pi * (-1) ^ ((D + 1) / 2) / 2 ^ (D - 3) *
          (x ^ (D - 2) * ∑ i ∈ Finset.range ((D - 3) / 2 + 1),
              (-1) ^ i * ((D - 2).choose i : ℝ) * x ^ (D - 2 - 2 * i)) /
          (1 - x ^ 2) ^ (D - 2)) ∧
    AnalyticOnNhd ℝ (sphereMI D c) (Set.Ioo 0 1) := by sorry

end CasiniHuerta.Geometry
