-- Prove2me | Theorems.hex_ab.hex_82.Thm_Komlos_exists_isColouring_mean_add_sum_mem_convexHull
-- name    : Komlos.exists_isColouring_mean_add_sum_mem_convexHull
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:06:45.265869+00:00
-- url     : https://prove2.me/theorems/ab8297a6-b741-480b-9be1-de5562b14e1c
-- title:
--   Komlos: exists is Colouring mean add sum mem convex Hull
-- statement:
--   Lemma 1.4: if `shiftDist P (6 • v i) ≤ 1 / 3` for every `i`, some colouring `ε` satisfies
--   `mean P + ∑ i, ε i • v i ∈ convexHull ℝ (P.support : Set E)`.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/SignedSums.lean#L32-L64
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/SignedSums.lean#L32-L64

module
public import Definitions.hex_d5.hex_32.Def_Komlos_Pullback
public import Definitions.hex_fe.hex_4c.Def_Komlos_Discrepancy
public import Definitions.hex_38.hex_3d.Def_Komlos_SignedSums
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
universe u

theorem Komlos.exists_isColouring_mean_add_sum_mem_convexHull (n : ℕ) :
    ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] (P : E →₀ ℝ),
    IsDist P → ∀ v : Fin n → E, (∀ i, shiftDist P ((6 : ℝ) • v i) ≤ 3⁻¹) →
    ∃ ε : Fin n → ℝ, IsColouring ε ∧
      mean P + ∑ i, ε i • v i ∈ convexHull ℝ (P.support : Set E) := by sorry
