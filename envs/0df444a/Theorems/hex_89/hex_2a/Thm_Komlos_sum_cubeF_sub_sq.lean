-- Prove2me | Theorems.hex_89.hex_2a.Thm_Komlos_sum_cubeF_sub_sq
-- name    : Komlos.sum_cubeF_sub_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:13:03.135773+00:00
-- url     : https://prove2.me/theorems/892aac37-6a38-4058-9d8a-a9ffb8b1c921
-- title:
--   Komlos: sum cube F sub sq
-- statement:
--   The Komlos construction uses the sum cube F sub sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Cube.lean#L70-L73
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Cube.lean#L70-L73

module
public import Definitions.hex_04.hex_76.Def_Komlos_Grid
public import Definitions.hex_d2.hex_a0.Def_Komlos_Hellinger
public import Definitions.hex_a9.hex_09.Def_Komlos_Cube
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset Finsupp

theorem Komlos.sum_cubeF_sub_sq {d N : ℕ} (hN : 0 < N) (a : Fin d → ℤ) {K : Finset ℤ}
    (hK : ∀ k, Function.support (fun j ↦ gridF N (j - a k)) ⊆ K) :
    ∑ g ∈ Fintype.piFinset (fun _ ↦ K), cubeF d N (g - a) ^ 2 = 1 := by sorry
