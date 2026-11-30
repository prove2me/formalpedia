-- Prove2me | Theorems.hex_d6.hex_c2.Thm_Komlos_pullback
-- name    : Komlos.pullback
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:02:43.403498+00:00
-- url     : https://prove2.me/theorems/d6c22ecb-a5ce-49e2-a1ef-a2270d04f19b
-- title:
--   Komlos: pullback
-- statement:
--   If `(z, β)` belongs to the convex hull of the support of `split (3 • w) P` and
--   `β ≥ 1 / 3`, then `z + e • w` belongs to the convex hull of the support of `P` for some
--   sign `e`.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Pullback.lean#L55-L92
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Pullback.lean#L55-L92

module
public import Definitions.hex_e4.hex_f5.Def_Komlos_Split
public import Definitions.hex_d5.hex_32.Def_Komlos_Pullback
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem Komlos.pullback {P : E →₀ ℝ} (hP : IsDist P) (w : E) {β : ℝ} (hβ : 3⁻¹ ≤ β) {z : E}
    (hmem : ((z, β) : E × ℝ) ∈ convexHull ℝ ((split ((3 : ℝ) • w) P).support : Set (E × ℝ))) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ z + e • w ∈ convexHull ℝ (P.support : Set E) := by sorry
