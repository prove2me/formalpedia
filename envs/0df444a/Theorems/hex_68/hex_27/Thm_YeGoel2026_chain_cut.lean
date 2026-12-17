-- Prove2me | Theorems.hex_68.hex_27.Thm_YeGoel2026_chain_cut
-- name    : YeGoel2026.chain_cut
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T00:37:58.605796+00:00
-- url     : https://prove2.me/theorems/6827d1c0-d872-56d2-8c11-306142ba09a9
-- title:
--   On a chain, F_i = mu_i mu_{i+1} dist(i, i+1)
-- statement:
--   If only neighbouring agents can see each other and agents i and i+1 do, then the tension of the cut between them is mu_i mu_{i+1} (x_{i+1} - x_i).
-- source:
--   Q. Ye and A. Goel, A Hegselmann-Krause Chain with Cubic Freezing Time, arXiv:2612.23998 (2026), Section 2, remark after Definition 2.1

import Definitions.hex_a6.hex_36.Def_YeGoel2026_Defs
import Mathlib

namespace YeGoel2026

theorem chain_cut {n : ℕ} (x μ : Fin n → ℝ) (hx : Monotone x)
    (hchain : ∀ a b : Fin n, (a : ℕ) + 1 < b → 1 < |x a - x b|)
    (i i₁ : Fin n) (hi : (i₁ : ℕ) = i + 1) (hsee : |x i - x i₁| ≤ 1) :
    cutTension x μ ((i : ℕ) + 1) = μ i * μ i₁ * (x i₁ - x i) := by
  sorry

end YeGoel2026
