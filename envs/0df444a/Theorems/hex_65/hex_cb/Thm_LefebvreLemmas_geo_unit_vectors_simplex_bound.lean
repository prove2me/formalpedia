-- Prove2me | Theorems.hex_65.hex_cb.Thm_LefebvreLemmas_geo_unit_vectors_simplex_bound
-- name    : LefebvreLemmas.geo_unit_vectors_simplex_bound
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:36:34.705691+00:00
-- url     : https://prove2.me/theorems/65cb2d3c-928f-51c9-b9fb-21242947382e
-- title:
--   Unit vectors simplex bound
-- statement:
--   Let $E$ be a real inner product space, $n\ge2$, and $u_1,\dots,u_n\in E$ with $\|u_i\|=1$. Then there exist $i\ne j$ with
--   $$\langle u_i,u_j\rangle\ge-\frac1{n-1}.$$
--   Equivalently, $n$ points on the unit sphere cannot have all pairwise angles larger than $\arccos(-\tfrac1{n-1})$, the angle of the regular simplex; this follows from $\|\sum_i u_i\|^2\ge0$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original formalization; folklore (simplex bound for spherical codes, cf. R. A. Rankin's bound on spherical codes).

import Mathlib

set_option autoImplicit false

open scoped RealInnerProductSpace

universe u

namespace LefebvreLemmas

/-- Simplex bound for spherical codes: among `n ≥ 2` unit vectors of a real inner product space, two with distinct indices have inner product at least `-1/(n-1)`. -/
theorem geo_unit_vectors_simplex_bound {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) (hn : 2 ≤ n) (u : Fin n → E) (hu : ∀ i, ‖u i‖ = 1) :
    ∃ i j, i ≠ j ∧ -1 / ((n : ℝ) - 1) ≤ ⟪u i, u j⟫ := by
  sorry

end LefebvreLemmas
