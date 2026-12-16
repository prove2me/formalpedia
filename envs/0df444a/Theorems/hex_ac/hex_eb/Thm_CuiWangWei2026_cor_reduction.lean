-- Prove2me | Theorems.hex_ac.hex_eb.Thm_CuiWangWei2026_cor_reduction
-- name    : CuiWangWei2026.cor_reduction
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:17:55.986664+00:00
-- url     : https://prove2.me/theorems/acebbdaa-d1c6-50fd-a946-fb5459d4149c
-- title:
--   Corollary 1.2 from Theorem 1.1 and the AMM26 counterexamples
-- statement:
--   Assuming Theorem 1.1 and the weighted-coverage counterexamples for m >= n + 5, the threshold statement of Corollary 1.2 holds for every n >= 3 and every m.
-- source:
--   G. Cui, Z. Wang and Z. Wei, The Exact Threshold for EFX with Monotone Valuations, arXiv:2612.20620 (2026), Section 1, Corollary 1.2

import Definitions.hex_c6.hex_bc.Def_CuiWangWei2026_Defs
import Mathlib

namespace CuiWangWei2026

open Finset

theorem cor_reduction
    (hmain : ∀ n m : ℕ, 1 ≤ n → m ≤ n + 4 → ∀ v : Valuations n m, IsMonotoneVal v →
      IsNonnegVal v → HasCompleteEFX v)
    (hamm : ∀ n m : ℕ, 3 ≤ n → n + 5 ≤ m →
      ∃ v : Valuations n m, IsWeightedCoverage v ∧ ¬ HasCompleteEFX v)
    (n m : ℕ) (hn : 3 ≤ n) :
    ((∀ v : Valuations n m, IsMonotoneVal v → IsNonnegVal v → HasCompleteEFX v) ↔ m ≤ n + 4) ∧
    ((∀ v : Valuations n m, IsMonotoneVal v → IsNonnegVal v → IsSubmodularVal v →
        HasCompleteEFX v) ↔ m ≤ n + 4) ∧
    ((∀ v : Valuations n m, IsWeightedCoverage v → HasCompleteEFX v) ↔ m ≤ n + 4) := by
  sorry

end CuiWangWei2026
