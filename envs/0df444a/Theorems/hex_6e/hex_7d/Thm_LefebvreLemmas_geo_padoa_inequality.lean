-- Prove2me | Theorems.hex_6e.hex_7d.Thm_LefebvreLemmas_geo_padoa_inequality
-- name    : LefebvreLemmas.geo_padoa_inequality
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:36:15.108781+00:00
-- url     : https://prove2.me/theorems/6e7d09c6-d031-524e-900e-94ed1925d971
-- title:
--   Padoa inequality
-- statement:
--   Let $a,b,c$ be points of a metric space and $p=d(a,b)$, $q=d(b,c)$, $r=d(c,a)$. Then
--   $$(p+q-r)(q+r-p)(r+p-q)\le pqr .$$
--   For a Euclidean triangle this is equivalent to Euler's inequality $R\ge2r$ between the circumradius and the inradius.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original formalization; folklore (Padoa's inequality; equivalent to Euler's triangle inequality R >= 2r).

import Mathlib

set_option autoImplicit false

universe u

namespace LefebvreLemmas

/-- Padoa's inequality in any metric space: for the side lengths `p = d(a,b)`, `q = d(b,c)`, `r = d(c,a)`, `(p + q - r)(q + r - p)(r + p - q) ≤ p q r` (equivalent to Euler's `R ≥ 2r` for triangles). -/
theorem geo_padoa_inequality {P : Type u} [MetricSpace P] (a b c : P) :
    (dist a b + dist b c - dist c a) * (dist b c + dist c a - dist a b) *
        (dist c a + dist a b - dist b c) ≤ dist a b * dist b c * dist c a := by
  sorry

end LefebvreLemmas
