-- Prove2me | Theorems.hex_a6.hex_10.Thm_CuiWangWei2026_cor_threshold
-- name    : CuiWangWei2026.cor_threshold
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:14:18.729525+00:00
-- url     : https://prove2.me/theorems/a6103c67-7fc3-5572-99af-ea8d0fe48624
-- title:
--   Corollary 1.2: the exact threshold n + 4
-- statement:
--   For n >= 3 and each class among monotone, monotone submodular and weighted coverage valuations, all n-agent instances with m goods in the class admit a complete EFX allocation if and only if m <= n + 4.
-- source:
--   G. Cui, Z. Wang and Z. Wei, The Exact Threshold for EFX with Monotone Valuations, arXiv:2612.20620 (2026), Corollary 1.2

import Definitions.hex_c6.hex_bc.Def_CuiWangWei2026_Defs
import Mathlib

namespace CuiWangWei2026

open Finset

theorem cor_threshold (n m : ℕ) (hn : 3 ≤ n) :
    ((∀ v : Valuations n m, IsMonotoneVal v → IsNonnegVal v → HasCompleteEFX v) ↔ m ≤ n + 4) ∧
    ((∀ v : Valuations n m, IsMonotoneVal v → IsNonnegVal v → IsSubmodularVal v →
        HasCompleteEFX v) ↔ m ≤ n + 4) ∧
    ((∀ v : Valuations n m, IsWeightedCoverage v → HasCompleteEFX v) ↔ m ≤ n + 4) := by
  sorry

end CuiWangWei2026
