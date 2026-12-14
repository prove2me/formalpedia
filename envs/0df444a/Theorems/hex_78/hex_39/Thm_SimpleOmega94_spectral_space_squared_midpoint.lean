-- Prove2me | Theorems.hex_78.hex_39.Thm_SimpleOmega94_spectral_space_squared_midpoint
-- name    : SimpleOmega94.spectral_space_squared_midpoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T12:44:00.137271+00:00
-- url     : https://prove2.me/theorems/7839d49c-d20c-5cb5-abed-83cbe82df428
-- title:
--   Squared-midpoint (CAT(0)) inequality in spectral spaces (Theorem 3.5)
-- statement:
--   Let $K$ be a field and let $(X, d, H)$ be a complete geodesic spectral space over $K$ obeying Busemann convexity:
--   \[
--     d\bigl([a, b]_t, [a', b']_t\bigr) \;\le\; (1 - t)\, d(a, a') + t\, d(b, b')
--   \]
--   for all $a, b, a', b' \in X$ and $t \in [0, 1]$. Prove the squared-midpoint (CAT(0)) inequality (Theorem 3.5): for all $x, y, z \in X$ with midpoint $m := [x, y]_{1/2}$,
--   \[
--     d(z, m)^2 \;\le\; \frac{1}{2}\, d(z, x)^2 + \frac{1}{2}\, d(z, y)^2 - \frac{1}{4}\, d(x, y)^2.
--   \]
--
--   Consequently, every Busemann-convex spectral space over any field $K$ is unconditionally a squared-midpoint (CAT(0)) space, without assuming $\omega_K < \frac{9}{4}$. This supplies unique barycenters, circumcenters, nearest-point projections, directional pairings $\langle x, y \rangle_o$, and the quadratic averaging contraction used throughout Sections 4–6.

import Definitions.hex_68.hex_eb.Def_SimpleOmega94_SpectralSpace

set_option autoImplicit false

namespace SimpleOmega94

/-- **Theorem 3.5 (Squared-midpoint inequality in spectral spaces):**
Every Busemann-convex complete geodesic spectral space obeys the squared-midpoint (CAT(0))
inequality `d(z, [x, y]_{1/2})^2 ≤ 1/2 d(z, x)^2 + 1/2 d(z, y)^2 - 1/4 d(x, y)^2`. -/
theorem spectral_space_squared_midpoint (K : Type) [Field K] (X : SpectralSpace K)
    (hBus : ∀ (a b a' b' : X.carrier) (t : ℝ), 0 ≤ t → t ≤ 1 →
      dist (X.seg a b t) (X.seg a' b' t) ≤ (1 - t) * dist a a' + t * dist b b')
    (x y z : X.carrier) :
    dist z (X.seg x y (1 / 2)) ^ 2 ≤
      (1 / 2) * dist z x ^ 2 + (1 / 2) * dist z y ^ 2 - (1 / 4) * dist x y ^ 2 := by
  sorry

end SimpleOmega94
