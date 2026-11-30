-- Prove2me | Theorems.hex_92.hex_ac.Thm_GraphBlocks_isNonseparable_iff
-- name    : GraphBlocks.isNonseparable_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:23:30.801128+00:00
-- url     : https://prove2.me/theorems/92ac725c-fd5d-5bfa-9e40-6538a78b36c3
-- title:
--   Graph Blocks: is Nonseparable iff
-- statement:
--   The Graph Blocks construction uses the is Nonseparable iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L190-L192
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L190-L192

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

theorem GraphBlocks.isNonseparable_iff {S : Set V} : IsNonseparable G S ↔
    SConn G S ∧ ∀ x ∈ S, 3 ≤ S.ncard → SConn G (S \ {x}) := by sorry
