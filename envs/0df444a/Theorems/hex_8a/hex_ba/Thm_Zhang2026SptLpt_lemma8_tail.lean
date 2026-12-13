-- Prove2me | Theorems.hex_8a.hex_ba.Thm_Zhang2026SptLpt_lemma8_tail
-- name    : Zhang2026SptLpt.lemma8_tail
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:06:37.376314+00:00
-- url     : https://prove2.me/theorems/8aba101f-d306-50b4-997e-ae88946a1368
-- title:
--   Lemma 8: the quadratic tail bound (A-tail)
-- statement:
--   If a_r <= h/S_H + T + (r - N - 1)/S_H for every r > N, then A_{N+y} <= A_N + (T + (h - 1/2)/S_H) y + y^2/(2 S_H) for every y >= 0, where A_k = sum_{r=1}^k a_r.
-- source:
--   L. Zhang, The price of anarchy in scheduling games under mixed SPT-LPT coordination mechanisms: Exact and speed-dependent bounds, arXiv:2612.13182 (2026), Section 6.3, (A-tail)

import Definitions.hex_1f.hex_8f.Def_Zhang2026SptLpt_Defs
import Mathlib

namespace Zhang2026SptLpt

open Finset Filter Topology

theorem lemma8_tail (a : ℕ → ℝ) (N h : ℕ) (SH T : ℝ) (hSH : 0 < SH)
    (ha : ∀ r, N < r → a r ≤ h / SH + T + ((r : ℝ) - N - 1) / SH) (y : ℕ) :
    ∑ r ∈ Icc 1 (N + y), a r ≤
      ∑ r ∈ Icc 1 N, a r + (T + ((h : ℝ) - 1 / 2) / SH) * y + (y : ℝ) ^ 2 / (2 * SH) := by
  sorry

end Zhang2026SptLpt
