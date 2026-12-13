-- Prove2me | Theorems.hex_ab.hex_09.Thm_Xiang2026Coherence_chsh_bound
-- name    : Xiang2026Coherence.chsh_bound
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:03:33.074633+00:00
-- url     : https://prove2.me/theorems/ab09afd6-d50d-5d4e-9e58-c455ad23df32
-- title:
--   CHSH bound for deterministic ±1 responses
-- statement:
--   For a0, a1, b0, b1 in {±1}, |a0b0 + a0b1 + a1b0 - a1b1| ≤ 2.
-- source:
--   Y. Xiang, The single-particle coherence witness in networks: exact classical bound and product-branch hierarchy, arXiv:2612.15921 (2026), Section 6, CHSH comparison

import Definitions.hex_36.hex_69.Def_Xiang2026Coherence_Defs
import Mathlib

namespace Xiang2026Coherence

open Finset

theorem chsh_bound (a0 a1 b0 b1 : ℤ) (ha0 : a0 = 1 ∨ a0 = -1) (ha1 : a1 = 1 ∨ a1 = -1)
    (hb0 : b0 = 1 ∨ b0 = -1) (hb1 : b1 = 1 ∨ b1 = -1) : |chsh a0 a1 b0 b1| ≤ 2 := by
  sorry

end Xiang2026Coherence
