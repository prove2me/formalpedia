-- Prove2me | Theorems.hex_91.hex_37.Thm_Komlos_discrepancy_le_of_forall_norm_le_one
-- name    : Komlos.discrepancy_le_of_forall_norm_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:46:42.817295+00:00
-- url     : https://prove2.me/theorems/9137426f-ebd7-59ed-9870-4f4dc42737c1
-- title:
--   Komlos: discrepancy le of forall norm le one
-- statement:
--   Theorem 1.2, Euclidean form: if `v i ∈ ℝ ^ κ` have Euclidean norm at most `1`, then the
--   matrix with columns `v i` has discrepancy at most `36`.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Main.lean#L90-L95
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Main.lean#L90-L95

module
public import Definitions.hex_a4.hex_4c.Def_Komlos_Approximation
public import Definitions.hex_b2.hex_d3.Def_Komlos_GridCase
public import Definitions.hex_2d.hex_81.Def_Komlos_Main
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset Matrix

theorem Komlos.discrepancy_le_of_forall_norm_le_one {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → EuclideanSpace ℝ κ) (hv : ∀ i, ‖v i‖ ≤ 1) :
    discrepancy (Matrix.of fun k i ↦ v i k) ≤ 36 := by sorry
