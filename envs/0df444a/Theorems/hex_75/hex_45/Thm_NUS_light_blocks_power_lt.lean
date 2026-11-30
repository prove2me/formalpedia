-- Prove2me | Theorems.hex_75.hex_45.Thm_NUS_light_blocks_power_lt
-- name    : NUS.light_blocks_power_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:25:27.625837+00:00
-- url     : https://prove2.me/theorems/754529da-f297-4908-93cb-9452c15e6eb8
-- title:
--   NUS: light blocks power lt
-- statement:
--   Blocks below `⌊log₂ p / 3⌋` satisfy the clean-rectangle power hypothesis.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1672-L1690
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1672-L1690

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.light_blocks_power_lt {n p : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (B : LiveBlocks n V) (hp : 64 ≤ p)
    (hlight : ∀ v, (B.block v).card < Nat.log 2 p / 3) :
    ∀ e : OrderedDistinct V,
      2 ^ ((B.block e.1.1).card + (B.block e.1.2).card - 2) < p := by sorry
