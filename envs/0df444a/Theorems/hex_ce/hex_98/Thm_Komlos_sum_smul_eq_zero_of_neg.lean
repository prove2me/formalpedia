-- Prove2me | Theorems.hex_ce.hex_98.Thm_Komlos_sum_smul_eq_zero_of_neg
-- name    : Komlos.sum_smul_eq_zero_of_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:33:54.786821+00:00
-- url     : https://prove2.me/theorems/ce98bd50-7fb6-4fd4-80d1-ad2a8593f38d
-- title:
--   Komlos: sum smul eq zero of neg
-- statement:
--   A symmetric distribution has mean zero after pushing forward along any additive map.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/NearInvariant.lean#L51-L59
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/NearInvariant.lean#L51-L59

module
public import Definitions.hex_a9.hex_09.Def_Komlos_Cube
public import Definitions.hex_13.hex_ac.Def_Komlos_Transport
public import Definitions.hex_3c.hex_27.Def_Komlos_NearInvariant
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset Finsupp

theorem Komlos.sum_smul_eq_zero_of_neg {E F : Type*} [AddCommGroup E] [AddCommGroup F] [Module ℝ F]
    (f : E →+ F) {P : E →₀ ℝ} (hP : ∀ x, P (-x) = P x) : (P.sum fun x r ↦ r • f x) = 0 := by sorry
