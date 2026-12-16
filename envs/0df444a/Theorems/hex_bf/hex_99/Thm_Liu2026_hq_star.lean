-- Prove2me | Theorems.hex_bf.hex_99.Thm_Liu2026_hq_star
-- name    : Liu2026.hq_star
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T21:32:23.830939+00:00
-- url     : https://prove2.me/theorems/bf990c49-5d2a-5cf0-882f-be586793ecee
-- title:
--   Lemma 4(a): H is closed under adjoints
-- statement:
--   The conjugate transpose of a quaternion matrix is a quaternion matrix.
-- source:
--   B. Liu, Rank-two scalar compressions and the dimension threshold for a correctable qubit, arXiv:2612.14414 (2026), Lemma 4(a)

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
import Mathlib

namespace Liu2026

open Matrix

theorem hq_star (h : Matrix (Fin 2) (Fin 2) ℂ) (hh : h ∈ Hq) : hᴴ ∈ Hq := by
  sorry

end Liu2026
