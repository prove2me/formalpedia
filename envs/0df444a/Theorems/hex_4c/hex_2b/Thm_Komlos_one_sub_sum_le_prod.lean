-- Prove2me | Theorems.hex_4c.hex_2b.Thm_Komlos_one_sub_sum_le_prod
-- name    : Komlos.one_sub_sum_le_prod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:26:09.51889+00:00
-- url     : https://prove2.me/theorems/4c2bebc8-4120-4a83-a120-edaf42a51876
-- title:
--   Komlos: one sub sum le prod
-- statement:
--   Weierstrass' product inequality.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Hellinger.lean#L58-L66
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Hellinger.lean#L58-L66

module
public import Definitions.hex_36.hex_f2.Def_Komlos_ShiftDistance
public import Definitions.hex_d2.hex_a0.Def_Komlos_Hellinger
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset
variable {E : Type*}

theorem Komlos.one_sub_sum_le_prod {ι : Type*} [LinearOrder ι] (s : Finset ι) (a : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ a i) (h1 : ∀ i ∈ s, a i ≤ 1) : 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by sorry
