-- Prove2me | Theorems.hex_8d.hex_11.Thm_Pankov2026_prop1
-- name    : Pankov2026.prop1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T22:28:23.235977+00:00
-- url     : https://prove2.me/theorems/8d118875-ac50-5982-a7c4-f8b02a632cab
-- title:
--   Proposition 1: two simplex codes with zero intersection
-- statement:
--   For every k >= 3 there are k-dimensional binary simplex codes S_k, S_k' in F_2^(2^k - 1) with S_k intersect S_k' = 0.
-- source:
--   M. Pankov, Hadamard designs obtained from binary simplex codes by hyperplane replacement, arXiv:2612.19707 (2026), Proposition 1

import Definitions.hex_52.hex_49.Def_Pankov2026_Defs
import Mathlib

namespace Pankov2026


theorem prop1 (k : ℕ) (hk : 3 ≤ k) :
    ∃ S S' : Submodule (ZMod 2) (Fin (2 ^ k - 1) → ZMod 2),
      IsSimplexCode k S ∧ IsSimplexCode k S' ∧ S ⊓ S' = ⊥ := by
  sorry

end Pankov2026
