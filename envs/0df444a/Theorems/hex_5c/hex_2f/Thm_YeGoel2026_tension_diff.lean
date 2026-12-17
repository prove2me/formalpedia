-- Prove2me | Theorems.hex_5c.hex_2f.Thm_YeGoel2026_tension_diff
-- name    : YeGoel2026.tension_diff
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T00:27:43.239546+00:00
-- url     : https://prove2.me/theorems/5c2f9749-68ce-5103-9a03-6c411097a5cc
-- title:
--   Lemma 2.2: the step of an agent is the difference of the tensions on its two sides
-- statement:
--   For sorted agents with positive masses, F_j - F_{j-1} = mu_j sigma_j s_j, where s_j is how far agent j moves in one round of the weighted rule.
-- source:
--   Q. Ye and A. Goel, A Hegselmann-Krause Chain with Cubic Freezing Time, arXiv:2612.23998 (2026), Lemma 2.2

import Definitions.hex_a6.hex_36.Def_YeGoel2026_Defs
import Mathlib

namespace YeGoel2026

theorem tension_diff {n : ℕ} (x μ : Fin n → ℝ) (hx : Monotone x) (hμ : ∀ k, 0 < μ k)
    (j : Fin n) :
    cutTension x μ ((j : ℕ) + 1) - cutTension x μ j = μ j * seenMass x μ j * (wStep x μ j - x j) := by
  sorry

end YeGoel2026
