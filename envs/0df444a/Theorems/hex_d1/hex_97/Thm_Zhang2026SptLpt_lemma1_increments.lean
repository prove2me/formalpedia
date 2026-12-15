-- Prove2me | Theorems.hex_d1.hex_97.Thm_Zhang2026SptLpt_lemma1_increments
-- name    : Zhang2026SptLpt.lemma1_increments
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T14:59:47.656938+00:00
-- url     : https://prove2.me/theorems/d197763b-15b5-5470-9a38-cbe841685344
-- title:
--   Lemma 1 (increment form): F(σ*) = sum_j Δ_j D_{n-j+1}
-- statement:
--   For jobs sorted by nondecreasing size, the optimal total completion time equals sum_j (p_j - p_{j-1}) D_{n-j+1} with p_0 = 0.
-- source:
--   L. Zhang, The price of anarchy in scheduling games under mixed SPT-LPT coordination mechanisms: Exact and speed-dependent bounds, arXiv:2612.13182 (2026), Section 2, Lemma 1 and (opt-increments)

import Definitions.hex_1f.hex_8f.Def_Zhang2026SptLpt_Defs
import Mathlib

namespace Zhang2026SptLpt

open Finset Filter Topology

theorem lemma1_increments (m : ℕ) (s : Fin m → ℝ) (hm : 0 < m) (hs : ∀ i, 0 < s i)
    (n : ℕ) (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (hpm : Monotone p) :
    optTotal p s = ∑ j : Fin n,
      (p j - (if h0 : (j : ℕ) = 0 then 0 else p ⟨(j : ℕ) - 1, by omega⟩)) * Dq s (n - j) := by
  sorry

end Zhang2026SptLpt
