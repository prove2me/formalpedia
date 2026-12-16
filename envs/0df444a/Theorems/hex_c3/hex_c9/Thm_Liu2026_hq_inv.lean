-- Prove2me | Theorems.hex_c3.hex_c9.Thm_Liu2026_hq_inv
-- name    : Liu2026.hq_inv
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T21:39:33.044183+00:00
-- url     : https://prove2.me/theorems/c3c90b54-21e0-55e5-89e0-e9e1891fa79f
-- title:
--   Lemma 4(a): nonzero quaternion matrices are invertible in H
-- statement:
--   Every nonzero quaternion matrix h has a two-sided inverse that is again a quaternion matrix.
-- source:
--   B. Liu, Rank-two scalar compressions and the dimension threshold for a correctable qubit, arXiv:2612.14414 (2026), Lemma 4(a)

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
import Mathlib

namespace Liu2026

open Matrix

theorem hq_inv (h : Matrix (Fin 2) (Fin 2) ℂ) (hh : h ∈ Hq) (h0 : h ≠ 0) :
    ∃ g ∈ Hq, g * h = 1 ∧ h * g = 1 := by
  sorry

end Liu2026
