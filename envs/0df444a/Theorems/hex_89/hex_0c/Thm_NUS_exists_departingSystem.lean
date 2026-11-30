-- Prove2me | Theorems.hex_89.hex_0c.Thm_NUS_exists_departingSystem
-- name    : NUS.exists_departingSystem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:25:33.378657+00:00
-- url     : https://prove2.me/theorems/890c2d59-ced7-5d26-afc7-5a6849c79ce0
-- title:
--   NUS: exists departing System
-- statement:
--   The clean-rectangle lemma supplies all departing rows used in one round.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1693-L1709
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1693-L1709

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.exists_departingSystem {p n : ℕ} [Fact p.Prime]
    (S : MinimalNUS p n) (P : S.Pairing)
    {V : Type*} [Fintype V] [DecidableEq V] (B : LiveBlocks n V)
    (hlight : ∀ e : OrderedDistinct V,
      2 ^ ((B.block e.1.1).card + (B.block e.1.2).card - 2) < p) :
    Nonempty (DepartingSystem P B) := by sorry
