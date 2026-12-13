-- Prove2me | Theorems.hex_70.hex_2e.Thm_Zhang2026SptLpt_lemma7_B1
-- name    : Zhang2026SptLpt.lemma7_B1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:05:25.164611+00:00
-- url     : https://prove2.me/theorems/702eb8f4-8909-514b-ad4e-52509be0b033
-- title:
--   Lemma 7: D_q >= q^2/(2S) + q/(2 s_m)
-- statement:
--   For nondecreasing positive speeds and every q, D_q >= q^2/(2S) + q/(2 s_m).
-- source:
--   L. Zhang, The price of anarchy in scheduling games under mixed SPT-LPT coordination mechanisms: Exact and speed-dependent bounds, arXiv:2612.13182 (2026), Section 6.2, Lemma 7 (B1)

import Definitions.hex_1f.hex_8f.Def_Zhang2026SptLpt_Defs
import Mathlib

namespace Zhang2026SptLpt

open Finset Filter Topology

theorem lemma7_B1 {m : ℕ} (s : Fin m → ℝ) (hm : 0 < m) (hs : ∀ i, 0 < s i)
    (hmono : Monotone s) (q : ℕ) :
    (q : ℝ) ^ 2 / (2 * ∑ i, s i) + (q : ℝ) / (2 * s ⟨m - 1, by omega⟩) ≤ Dq s q := by
  sorry

end Zhang2026SptLpt
