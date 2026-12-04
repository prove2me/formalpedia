-- Prove2me | Theorems.hex_ad.hex_00.Thm_LefebvreLemmas_geo_sq_sum_le_card_support_mul_sum_sq
-- name    : LefebvreLemmas.geo_sq_sum_le_card_support_mul_sum_sq
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:36:33.855481+00:00
-- url     : https://prove2.me/theorems/ad008e23-efed-536b-931a-af945af9a7ab
-- title:
--   Second moment support
-- statement:
--   For a finite set $S$ and real numbers $(x_i)_{i\in S}$,
--   $$\Big(\sum_{i\in S}x_i\Big)^2\le \#\{i\in S: x_i\neq0\}\cdot\sum_{i\in S}x_i^2 .$$
--   For $X$ uniform on $S$ this is the second moment bound $\Pr[X\ne0]\ge \mathbb E[X]^2/\mathbb E[X^2]$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original formalization; folklore (finite form of the second moment method, via Cauchy–Schwarz on the support).

import Mathlib

set_option autoImplicit false

universe u

namespace LefebvreLemmas

/-- Finite second moment method: `(∑ x_i)² ≤ #{i | x_i ≠ 0} · ∑ x_i²`, i.e. `P(X ≠ 0) ≥ E[X]² / E[X²]` for the uniform measure on a finite set. -/
theorem geo_sq_sum_le_card_support_mul_sum_sq {ι : Type u} (s : Finset ι) (x : ι → ℝ) :
    (∑ i ∈ s, x i) ^ 2 ≤ (s.filter (fun i => x i ≠ 0)).card * ∑ i ∈ s, x i ^ 2 := by
  sorry

end LefebvreLemmas
