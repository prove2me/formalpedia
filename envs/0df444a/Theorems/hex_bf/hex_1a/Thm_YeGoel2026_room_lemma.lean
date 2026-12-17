-- Prove2me | Theorems.hex_bf.hex_1a.Thm_YeGoel2026_room_lemma
-- name    : YeGoel2026.room_lemma
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T00:53:26.458187+00:00
-- url     : https://prove2.me/theorems/bf1addc0-d658-5fff-8749-09e819df11ed
-- title:
--   Lemma 3.1 (room): a settled cell has F_c + F_{c+1} = (2q+2) dist(c, c+2)
-- statement:
--   If the only edge besides neighbours is the one between c and c+2, which see each other, and the masses are 1, 2q, 1, then F_c + F_{c+1} = (2q + 2)(x_{c+2} - x_c).
-- source:
--   Q. Ye and A. Goel, A Hegselmann-Krause Chain with Cubic Freezing Time, arXiv:2612.23998 (2026), Lemma 3.1

import Definitions.hex_a6.hex_36.Def_YeGoel2026_Defs
import Mathlib

namespace YeGoel2026

theorem room_lemma {n : ℕ} (x μ : Fin n → ℝ) (q : ℝ) (hx : Monotone x)
    (c c₁ c₂ : Fin n) (h₁ : (c₁ : ℕ) = c + 1) (h₂ : (c₂ : ℕ) = c + 2)
    (hchain : ∀ a b : Fin n, (a : ℕ) + 1 < b → |x a - x b| ≤ 1 → a = c ∧ b = c₂)
    (hm0 : μ c = 1) (hm1 : μ c₁ = 2 * q) (hm2 : μ c₂ = 1)
    (hs : |x c - x c₂| ≤ 1) :
    cutTension x μ ((c : ℕ) + 1) + cutTension x μ ((c : ℕ) + 2) = (2 * q + 2) * (x c₂ - x c) := by
  sorry

end YeGoel2026
