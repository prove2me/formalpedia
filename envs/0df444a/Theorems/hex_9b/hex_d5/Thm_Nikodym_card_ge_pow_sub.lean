-- Prove2me | Theorems.hex_9b.hex_d5.Thm_Nikodym_card_ge_pow_sub
-- name    : Nikodym.card_ge_pow_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:31:21.232708+00:00
-- url     : https://prove2.me/theorems/9bd5ba85-5d29-55f4-b09e-196c718f4f72
-- title:
--   Nikodym: card ge pow sub
-- statement:
--   **Lower bound, real form** (blueprint node C11).  Every Nikodym set `N ⊆ F^d`, `d ≥ 2`,
--   satisfies `|N| ≥ q ^ d - (8 d ^ 2 + 1) · q ^ (d - 2 ^ (1 - d))`, where `q = |F|`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Main.lean#L51-L55
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Main.lean#L51-L55

import Definitions.hex_71.hex_96.Def_Nikodym_Definition
import Definitions.hex_98.hex_72.Def_Nikodym_LowerBound_Main
import Definitions.hex_60.hex_49.Def_Nikodym_LowerBound_Algebra_Assembly
import Definitions.hex_bd.hex_c1.Def_Nikodym_Construction_Main
import Definitions.hex_f1.hex_5e.Def_Nikodym_Main
set_option autoImplicit true
open Real
open Nikodym
variable {F : Type*} [Field F] [Fintype F] {d : ℕ}

theorem Nikodym.card_ge_pow_sub (hd : 2 ≤ d) (N : Finset (Fin d → F)) (hN : IsNikodym N) :
    (Fintype.card F : ℝ) ^ d -
        (8 * d ^ 2 + 1) * (Fintype.card F : ℝ) ^ ((d : ℝ) - 2 ^ (1 - (d : ℝ))) ≤
      N.card := by sorry
