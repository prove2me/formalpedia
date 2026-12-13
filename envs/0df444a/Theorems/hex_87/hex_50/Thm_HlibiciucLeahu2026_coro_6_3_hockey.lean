-- Prove2me | Theorems.hex_87.hex_50.Thm_HlibiciucLeahu2026_coro_6_3_hockey
-- name    : HlibiciucLeahu2026.coro_6_3_hockey
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:07:01.903696+00:00
-- url     : https://prove2.me/theorems/8750fe25-fd4d-5f97-ae69-cad9e4b68f86
-- title:
--   Corollary 6.3: the hockey-stick identity behind (6.6)
-- statement:
--   ∑_{j=r}^{n} C(j-1, r-1) = C(n, r) for r ≥ 1.
-- source:
--   A. Hlibiciuc, A. Leahu, Latent Bivariate Laws from Pairwise Min-Max: Identification and Reconstruction, arXiv:2612.15757 (2026), Corollary 6.3

import Definitions.hex_e0.hex_b4.Def_HlibiciucLeahu2026_Defs
import Mathlib

namespace HlibiciucLeahu2026

open MeasureTheory Filter Topology Finset

theorem coro_6_3_hockey (n r : ℕ) (hr : 1 ≤ r) :
    ∑ j ∈ Finset.Icc r n, Nat.choose (j - 1) (r - 1) = Nat.choose n r := by
  sorry

end HlibiciucLeahu2026
