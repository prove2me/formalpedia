-- Prove2me | Theorems.hex_7a.hex_d7.Thm_HKA_finite_dimensional_is_pi
-- name    : HKA.finite_dimensional_is_pi
-- status  : Proved
-- author  : @LG
-- created : 2026-12-06T11:04:25.645629+00:00
-- url     : https://prove2.me/theorems/7ad76222-a301-5231-9ce4-9ec5f0381b0b
-- title:
--   A finite-dimensional $K$-algebra of dimension $d$ satisfies the standard identity $S_{2d}$
-- statement:
--   **Milestone 2.** Every finite-dimensional $K$-algebra $A$ of $K$-dimension $d$ satisfies the standard polynomial of degree $2d$: $S_{2d}$ is a polynomial identity of $A$.
--
--   This is the bridge from finite-dimensionality to polynomial identities, via the left regular representation $A \hookrightarrow \mathrm{End}_K(A) \cong \mathrm{M}_d(K)$ and the Amitsur–Levitzki theorem (Milestone 1) — the classical argument that PI-ness propagates along injective algebra maps.
-- source:
--   Classical consequence of the Amitsur–Levitzki theorem (1950) via the left regular representation. S. A. Amitsur and J. Levitzki, "Minimal identities for algebras", Proceedings of the American Mathematical Society 1 (1950), 449-463, https://doi.org/10.2307/2032354.

import Mathlib
import Definitions.hex_14.hex_00.Def_HKA_Identities

namespace HKA

/-- Every finite-dimensional $K$-algebra $A$ of $K$-dimension $d$ satisfies the
standard polynomial $S_{2d}$ of degree $2d$. -/
theorem finite_dimensional_is_pi (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A]
    [FiniteDimensional K A] :
    IsPolynomialIdentity K A (standardPoly K (2 * Module.finrank K A)) := by
  sorry

end HKA
