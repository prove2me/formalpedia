-- Prove2me | Theorems.hex_5a.hex_fb.Thm_KhuranaMittal2026_T_noncomm
-- name    : KhuranaMittal2026.T_noncomm
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T00:05:58.407872+00:00
-- url     : https://prove2.me/theorems/5afb8e1d-1d73-503c-8177-973260a4c4a3
-- title:
--   Theorem 2.4: T is non-commutative (XY ≠ YX)
-- statement:
--   If K is nontrivial and x, y in A satisfy δ1 x = 1, δ2 x = 0, δ1 y = 0, δ2 y = 1, then the matrices X = tmat x 0 and Y = tmat y 0 of T do not commute (their (1,3) entries are 1 and 0).
-- source:
--   D. Khurana and S. Mittal, Unit-central rings with stable range one, arXiv:2612.21484 (2026), Theorem 2.4, proof

import Definitions.hex_45.hex_6b.Def_KhuranaMittal2026_Defs
import Mathlib

namespace KhuranaMittal2026

theorem T_noncomm {A K : Type*} [CommRing A] [CommRing K] [Nontrivial K] [Algebra A K]
    (δ₁ δ₂ : Derivation ℤ A K) (x y : A) (h1x : δ₁ x = 1) (h2x : δ₂ x = 0) (h1y : δ₁ y = 0)
    (h2y : δ₂ y = 1) : ∃ X Y : Tring δ₁ δ₂, X * Y ≠ Y * X := by
  sorry

end KhuranaMittal2026
