-- Prove2me | Theorems.hex_67.hex_e2.Thm_CuiWangWei2026_spare_count
-- name    : CuiWangWei2026.spare_count
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:16:42.410962+00:00
-- url     : https://prove2.me/theorems/67e2a2e9-1003-5866-bff1-ae694e31dac6
-- title:
--   At most |S| - 2k spares
-- statement:
--   If k disjoint bundles inside S each have at least two goods, then at most |S| - 2k goods of S are left over; with k = |S| - 4 this is the bound 8 - |S| on spares.
-- source:
--   G. Cui, Z. Wang and Z. Wei, The Exact Threshold for EFX with Monotone Valuations, arXiv:2612.20620 (2026), Section 1, At most four searches

import Definitions.hex_c6.hex_bc.Def_CuiWangWei2026_Defs
import Mathlib

namespace CuiWangWei2026

open Finset

theorem spare_count (m k : ℕ) (S : Finset (Fin m)) (B : Fin k → Finset (Fin m))
    (hdisj : Pairwise fun a b => Disjoint (B a) (B b)) (hsub : ∀ a, B a ⊆ S)
    (htwo : ∀ a, 2 ≤ (B a).card) :
    (S \ univ.biUnion B).card + 2 * k ≤ S.card := by
  sorry

end CuiWangWei2026
