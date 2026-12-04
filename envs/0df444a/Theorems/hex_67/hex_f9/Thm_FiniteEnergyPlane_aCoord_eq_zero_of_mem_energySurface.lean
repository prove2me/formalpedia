-- Prove2me | Theorems.hex_67.hex_f9.Thm_FiniteEnergyPlane_aCoord_eq_zero_of_mem_energySurface
-- name    : FiniteEnergyPlane.aCoord_eq_zero_of_mem_energySurface
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T20:51:35.78503+00:00
-- url     : https://prove2.me/theorems/67f91c43-914b-5fa2-b7de-2bfc9774471d
-- title:
--   The $\mathbb{R}$-coordinate of the symplectization vanishes on the level $S$
-- statement:
--   Let $S=H^{-1}(1)$ be a strictly star-shaped level in $\mathbb{R}^{2n+2}$. Write each $y\ne 0$ as $y=r(y)^{-1}x$ with $x\in S$ and $r(y)>0$, and let $a(y)=-\tfrac12\log r(y)$ be the $\mathbb{R}$-coordinate of the identification $\mathbb{R}^{2n+2}\setminus\{0\}\cong\mathbb{R}\times S$.
--
--   Then $a(x)=0$ for every $x\in S$: the level $S$ is the slice $\{0\}\times S$.
--
--   This is used to see that maps with boundary on a surface in $S$ have vanishing $\mathbb{R}$-coordinate on the boundary.
--
--   **Formalization Note** The coordinate is `aCoord H`, defined through `scaleToS H`; the hypothesis $x\in S$ is `H x = 1`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 1 (the identification of R^4 minus the origin with R × S)

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

/-- On a strictly star-shaped level `S = H⁻¹(1)` the `ℝ`-coordinate of the symplectization vanishes:
`aCoord H x = 0` for every `x` with `H x = 1`. -/
theorem aCoord_eq_zero_of_mem_energySurface {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (x : V n) (hx : H x = 1) : aCoord H x = 0 := by
  sorry

end FiniteEnergyPlane
