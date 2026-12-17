-- Prove2me | Theorems.hex_53.hex_83.Thm_Ma2026_cayley
-- name    : Ma2026.cayley
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T06:54:39.854178+00:00
-- url     : https://prove2.me/theorems/53833f89-4231-5662-81ca-7f6488735de5
-- title:
--   The Cayley transform H = (V - I)(V + I)^(-1) and its inverse
-- statement:
--   If V + I is invertible and H = (V - I)(V + I)^(-1), then H = I - 2 (V + I)^(-1), I - H is invertible, and V = (I + H)(I - H)^(-1).
-- source:
--   S. Ma, Minimal real symmetric majorants of Hermitian matrices with applications to Gaussian quantum states, arXiv:2612.24548 (2026), Section 5, Cayley transform equation (eq-cayley)

import Definitions.hex_1e.hex_22.Def_Ma2026_Defs
import Mathlib

namespace Ma2026

open Matrix
open scoped ComplexOrder

theorem cayley {k : Type*} [Fintype k] [DecidableEq k] (V : Matrix k k ℝ) (hV : IsUnit (V + 1)) :
    let H := (V - 1) * (V + 1)⁻¹
    H = 1 - (2 : ℝ) • (V + 1)⁻¹ ∧ IsUnit (1 - H) ∧ V = (1 + H) * (1 - H)⁻¹ := by
  sorry

end Ma2026
