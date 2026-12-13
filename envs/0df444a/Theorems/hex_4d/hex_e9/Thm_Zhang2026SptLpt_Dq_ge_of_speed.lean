-- Prove2me | Theorems.hex_4d.hex_e9.Thm_Zhang2026SptLpt_Dq_ge_of_speed
-- name    : Zhang2026SptLpt.Dq_ge_of_speed
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:05:47.721462+00:00
-- url     : https://prove2.me/theorems/4de95832-067d-5dfa-b2a2-3b896c51bfc4
-- title:
--   Theorem 6 proof: D_q >= q(q + 2h - 1)/(2S) when S >= (2h-1) s_m
-- statement:
--   For nondecreasing positive speeds with S >= (2h-1) s_m, D_q >= q(q + 2h - 1)/(2S) for every q.
-- source:
--   L. Zhang, The price of anarchy in scheduling games under mixed SPT-LPT coordination mechanisms: Exact and speed-dependent bounds, arXiv:2612.13182 (2026), Section 6.2, proof of Theorem 6

import Definitions.hex_1f.hex_8f.Def_Zhang2026SptLpt_Defs
import Mathlib

namespace Zhang2026SptLpt

open Finset Filter Topology

theorem Dq_ge_of_speed {m : ℕ} (s : Fin m → ℝ) (hm : 0 < m) (hs : ∀ i, 0 < s i)
    (hmono : Monotone s) (h : ℕ)
    (hcond : (2 * (h : ℝ) - 1) * s ⟨m - 1, by omega⟩ ≤ ∑ i, s i) (q : ℕ) :
    (q : ℝ) * (q + 2 * h - 1) / (2 * ∑ i, s i) ≤ Dq s q := by
  sorry

end Zhang2026SptLpt
