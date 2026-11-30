-- Prove2me | Theorems.hex_65.hex_96.Thm_Nikodym_LowerBound_card_compl_pow_mul_card_le_of_interface
-- name    : Nikodym.LowerBound.card_compl_pow_mul_card_le_of_interface
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:45:19.770195+00:00
-- url     : https://prove2.me/theorems/6596cc69-45d9-44b7-97a9-9bc2663b1918
-- title:
--   Lower Bound: card compl pow mul card le of interface
-- statement:
--   Blueprint C10: **the Nikodym lower bound in natural-number form**, conditional on the
--   algebraic interface. For a Nikodym set `N ⊆ F^d` with `d ≥ 2`, `q = |F|`, `C = 8 d² + 1` and
--   `m = 2 ^ (d - 1)`, one has `|F^d \ N| ^ m * q ≤ C ^ m * q ^ (d m)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Main.lean#L56-L65
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Main.lean#L56-L65

import Definitions.hex_71.hex_96.Def_Nikodym_Definition
import Definitions.hex_68.hex_fb.Def_Nikodym_LowerBound_CarrierBound
import Definitions.hex_98.hex_72.Def_Nikodym_LowerBound_Main
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {F : Type*} [Field F] [Fintype F] {d : ℕ}

theorem Nikodym.LowerBound.card_compl_pow_mul_card_le_of_interface (H : AlgebraInterface F d) (hd : 2 ≤ d)
    (N : Finset (Fin d → F)) (hN : IsNikodym N) :
    (Fintype.card F ^ d - N.card) ^ 2 ^ (d - 1) * Fintype.card F ≤
      (8 * d ^ 2 + 1) ^ 2 ^ (d - 1) * Fintype.card F ^ (d * 2 ^ (d - 1)) := by sorry
