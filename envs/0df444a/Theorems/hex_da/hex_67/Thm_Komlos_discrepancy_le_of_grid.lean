-- Prove2me | Theorems.hex_da.hex_67.Thm_Komlos_discrepancy_le_of_grid
-- name    : Komlos.discrepancy_le_of_grid
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:37:49.845345+00:00
-- url     : https://prove2.me/theorems/da674dee-630b-4fc7-9234-5c5be7de7c85
-- title:
--   Komlos: discrepancy le of grid
-- statement:
--   The Komlós conjecture for grid vectors: a matrix whose columns lie on the grid
--   `N⁻¹ • ℤ ^ d` and have Euclidean norm at most `1` has discrepancy at most `36`.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/GridCase.lean#L27-L49
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/GridCase.lean#L27-L49

module
public import Definitions.hex_3c.hex_27.Def_Komlos_NearInvariant
public import Definitions.hex_38.hex_3d.Def_Komlos_SignedSums
public import Definitions.hex_b2.hex_d3.Def_Komlos_GridCase
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset Matrix

theorem Komlos.discrepancy_le_of_grid {d n N : ℕ} (hN : 0 < N) (g : Fin n → Fin d → ℤ)
    (hg : ∀ i, ∑ k, ((g i k : ℝ) / N) ^ 2 ≤ 1) :
    discrepancy (Matrix.of fun (k : Fin d) (i : Fin n) ↦ (g i k : ℝ) / N) ≤ 36 := by sorry
