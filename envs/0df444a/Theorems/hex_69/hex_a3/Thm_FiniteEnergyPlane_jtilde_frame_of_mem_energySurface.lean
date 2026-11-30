-- Prove2me | Theorems.hex_69.hex_a3.Thm_FiniteEnergyPlane_jtilde_frame_of_mem_energySurface
-- name    : FiniteEnergyPlane.jtilde_frame_of_mem_energySurface
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-27T10:02:23.180379+00:00
-- url     : https://prove2.me/theorems/69a32b34-709e-5aa6-b1bd-4d3fa7f127bf
-- title:
--   An adapted frame for the symplectization structure along a point of the level
-- statement:
--   Let $S = H^{-1}(1) \subset \mathbb{R}^4$ be a strictly star-shaped level, $J$ a $d\lambda_0$-compatible complex structure on $\xi$, $x \in S$, and $u$ a vector tangent to $S$ at $x$ (i.e. $dH(x)u = 0$) whose contact component $\pi u = u - \lambda_0(x)(u) R(x)$ is nonzero. Let $\rho > 0$ and $k \ne 0$, and put
--   $$e_1 = 2\rho\, x, \qquad e_2 = \rho k\, R(x), \qquad e_3 = \rho\, u, \qquad e_4 = \rho\, J(x)\pi u .$$
--   Then $e_1, e_2, e_3, e_4$ are linearly independent, and for all real $\alpha, \beta, s, t$ there are $\alpha', \beta'$ with
--   $$\tilde J(\rho x)(\alpha e_1 + \beta e_2 + s e_3 + t e_4) = \alpha' e_1 + \beta' e_2 - t e_3 + s e_4 .$$
--
--   **Role.** At a point $\rho x$ of the trivial cylinder over a point of $S$, this frame is adapted to the symplectization structure $\tilde J$: the last two coefficients $(s, t)$ are rotated by $\tilde J$ exactly as multiplication by $i$ on $s + it$, modulo the span of $\partial_a$ and the lifted Reeb field. It is the linear algebra behind complex normal coordinates along $\mathbb{R} \times x(\mathbb{R})$.
--
--   **Formalization Note** `Jtilde H J y` is $\tilde J(y)$ and `piXi H x u` is $\pi u$; $V\,1 = \mathbb{R}^4$.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, A characterisation of the tight three-sphere, Duke Math. J. 81 (1995), Section 4; U. Hryniewicz, Fast finite-energy planes in symplectizations and applications, Trans. AMS 364 (2012), arXiv:0812.4076

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- A `J̃`-adapted frame at the point `ρ x` of the trivial cylinder (`x ∈ S`, `ρ > 0`). Let `u` be
tangent to `S` at `x` with nonzero contact component `pu u = u - λ₀(x)(u) R(x)`, and `k ≠ 0`. The four
vectors `(2ρ) x`, `(ρ k) R(x)`, `ρ u`, `ρ J(x)(pu u)` are linearly independent, and `J̃(ρ x)` maps
their span to itself, acting on the last two coefficients `(s, t)` as multiplication by `i`
(`(s, t) ↦ (-t, s)`) modulo the first two vectors. -/
theorem jtilde_frame_of_mem_energySurface (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (x : V 1)
    (hx : x ∈ energySurface H) (u : V 1) (hu : fderiv ℝ H x u = 0) (hpu : piXi H x u ≠ 0)
    (ρ k : ℝ) (hρ : 0 < ρ) (hk : k ≠ 0) :
    (∀ α β s t : ℝ, α • ((2 * ρ) • x) + β • ((ρ * k) • reeb H x) + s • (ρ • u) +
        t • (ρ • J x (piXi H x u)) = 0 → α = 0 ∧ β = 0 ∧ s = 0 ∧ t = 0) ∧
    ∀ α β s t : ℝ, ∃ α' β' : ℝ,
      Jtilde H J (ρ • x) (α • ((2 * ρ) • x) + β • ((ρ * k) • reeb H x) + s • (ρ • u) +
          t • (ρ • J x (piXi H x u))) =
        α' • ((2 * ρ) • x) + β' • ((ρ * k) • reeb H x) + (-t) • (ρ • u) +
          s • (ρ • J x (piXi H x u)) := by
  sorry

end FiniteEnergyPlane
