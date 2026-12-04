-- Prove2me | Theorems.hex_db.hex_1e.Thm_LefebvreLemmas_geo_leibniz_centroid_identity
-- name    : LefebvreLemmas.geo_leibniz_centroid_identity
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:36:10.817303+00:00
-- url     : https://prove2.me/theorems/db1e6541-861c-5d5f-8859-b541394f4c8c
-- title:
--   Leibniz centroid identity
-- statement:
--   Let $E$ be a real inner product space, $p_1,\dots,p_n\in E$ with $n\ge 1$, and $g=\frac1n\sum_i p_i$ their centroid. Then for every $x\in E$,
--   $$\sum_{i=1}^n \|x-p_i\|^2 = n\,\|x-g\|^2 + \sum_{i=1}^n \|p_i-g\|^2 .$$
--   In particular the centroid is the unique minimiser of $x\mapsto\sum_i\|x-p_i\|^2$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original formalization; folklore (Leibniz's formula for the centroid, also known as the König–Huygens / parallel-axis theorem).

import Mathlib

set_option autoImplicit false

open scoped RealInnerProductSpace

universe u v

namespace LefebvreLemmas

/-- Leibniz's centroid identity (König–Huygens): for finitely many points `p i` with centroid `g` in a real inner product space and any point `x`, `∑ ‖x - p i‖² = n ‖x - g‖² + ∑ ‖p i - g‖²`. -/
theorem geo_leibniz_centroid_identity {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type v} [Fintype ι] [Nonempty ι] (p : ι → E) (x : E) :
    ∑ i, ‖x - p i‖ ^ 2 =
      (Fintype.card ι : ℝ) * ‖x - (Fintype.card ι : ℝ)⁻¹ • ∑ i, p i‖ ^ 2 +
        ∑ i, ‖p i - (Fintype.card ι : ℝ)⁻¹ • ∑ i, p i‖ ^ 2 := by
  sorry

end LefebvreLemmas
