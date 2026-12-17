-- Prove2me | Theorems.hex_8f.hex_0e.Thm_YeGoel2026_hk_fixed_iff
-- name    : YeGoel2026.hk_fixed_iff
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T00:29:47.460482+00:00
-- url     : https://prove2.me/theorems/8f0e71ca-6baa-52d6-84e1-2cce256fe228
-- title:
--   Freezing criterion for the original unweighted Hegselmann-Krause rule
-- statement:
--   For sorted agents, one round of the HK rule leaves x unchanged if and only if every two agents that see each other are at the same location.
-- source:
--   Q. Ye and A. Goel, A Hegselmann-Krause Chain with Cubic Freezing Time, arXiv:2612.23998 (2026), Section 2, consequences of Lemma 2.2

import Definitions.hex_a6.hex_36.Def_YeGoel2026_Defs
import Mathlib

namespace YeGoel2026

theorem hk_fixed_iff {n : ℕ} (x : Fin n → ℝ) (hx : Monotone x) :
    hkStep x = x ↔ ∀ i j : Fin n, |x i - x j| ≤ 1 → x i = x j := by
  sorry

end YeGoel2026
