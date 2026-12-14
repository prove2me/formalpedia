-- Prove2me | Theorems.hex_cd.hex_2f.Thm_BuenoPerez2026_quad_compl
-- name    : BuenoPerez2026.quad_compl
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T01:27:42.244469+00:00
-- url     : https://prove2.me/theorems/cd2fe003-582a-560b-b89b-4e4551088633
-- title:
--   x^T L_(complement) x = n |x|^2 - x^T L_G x for x orthogonal to the all-ones vector
-- statement:
--   For x with coordinate sum zero, the Laplacian quadratic form of the complement is n |x|^2 minus that of G.
-- source:
--   M. I. Bueno and J. Pérez, Algebraic connectivity of complementary graphs at fixed order, arXiv:2612.17055 (2026), Section 3

import Definitions.hex_ae.hex_11.Def_BuenoPerez2026_Defs
import Mathlib

namespace BuenoPerez2026

open Matrix

theorem quad_compl {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n → ℝ)
    (hx : ∑ i, x i = 0) :
    x ⬝ᵥ (Gᶜ.lapMatrix ℝ *ᵥ x) = n * (x ⬝ᵥ x) - x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
  sorry

end BuenoPerez2026
