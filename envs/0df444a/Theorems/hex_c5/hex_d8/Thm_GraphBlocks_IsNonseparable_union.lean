-- Prove2me | Theorems.hex_c5.hex_d8.Thm_GraphBlocks_IsNonseparable_union
-- name    : GraphBlocks.IsNonseparable.union
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:49:03.665366+00:00
-- url     : https://prove2.me/theorems/c5d83ff1-5fc1-5568-a645-44864fa2149a
-- title:
--   Is Nonseparable: union
-- statement:
--   **Union lemma.** Two nonseparable sets sharing at least two vertices have a nonseparable
--   union.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L226-L239
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L226-L239

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
open ErdosRubinTaylor
variable {G}

theorem GraphBlocks.IsNonseparable.union [Finite V] {S T : Set V} (hS : IsNonseparable G S)
    (hT : IsNonseparable G T) (h2 : 2 ≤ (S ∩ T).ncard) : IsNonseparable G (S ∪ T) := by sorry
