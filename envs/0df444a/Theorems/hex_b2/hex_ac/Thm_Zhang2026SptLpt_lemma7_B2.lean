-- Prove2me | Theorems.hex_b2.hex_ac.Thm_Zhang2026SptLpt_lemma7_B2
-- name    : Zhang2026SptLpt.lemma7_B2
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:05:37.538172+00:00
-- url     : https://prove2.me/theorems/b2acdc8a-2086-5c00-9a0b-733022943c5e
-- title:
--   Lemma 7: D_q >= (q + m/2)^2/(2S) - (1/8) sum_i 1/s_i
-- statement:
--   For positive speeds and every q, D_q >= (q + m/2)^2/(2S) - (1/8) sum_i 1/s_i.
-- source:
--   L. Zhang, The price of anarchy in scheduling games under mixed SPT-LPT coordination mechanisms: Exact and speed-dependent bounds, arXiv:2612.13182 (2026), Section 6.2, Lemma 7 (B2)

import Definitions.hex_1f.hex_8f.Def_Zhang2026SptLpt_Defs
import Mathlib

namespace Zhang2026SptLpt

open Finset Filter Topology

theorem lemma7_B2 {m : ℕ} (s : Fin m → ℝ) (hm : 0 < m) (hs : ∀ i, 0 < s i) (q : ℕ) :
    ((q : ℝ) + m / 2) ^ 2 / (2 * ∑ i, s i) - (1 / 8) * ∑ i, 1 / s i ≤ Dq s q := by
  sorry

end Zhang2026SptLpt
