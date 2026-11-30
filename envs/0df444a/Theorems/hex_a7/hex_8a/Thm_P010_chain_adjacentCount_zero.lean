-- Prove2me | Theorems.hex_a7.hex_8a.Thm_P010_chain_adjacentCount_zero
-- name    : P010.chain_adjacentCount_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T19:36:02.718718+00:00
-- url     : https://prove2.me/theorems/a78a100d-f81a-494f-8722-42d14dbc1fdc
-- title:
--   P010: chain adjacent Count zero
-- statement:
--   A genuine path in the non-coprime graph contributes zero
--   coprime adjacencies. This connects the graph representation with the
--   extremal quantity in the submitted manuscript.
--
--   Source: https://github.com/gsidoine/coprime-adjacencies-lean/blob/4ccf4a1d94ccf83473bcacf87ddd9117274ec945/CoprimeAdjacencies/Proof.lean#L220-L233
-- source:
--   https://github.com/gsidoine/coprime-adjacencies-lean/blob/4ccf4a1d94ccf83473bcacf87ddd9117274ec945/CoprimeAdjacencies/Proof.lean#L220-L233

module
public import Definitions.hex_30.hex_1a.Def_CoprimeAdjacencies_Statement
public import Definitions.hex_88.hex_b5.Def_CoprimeAdjacencies_CompatMaxPrimeFac
public import Definitions.hex_9e.hex_f6.Def_CoprimeAdjacencies_Proof
set_option autoImplicit true
@[expose] public section
public section
open P010

theorem P010.chain_adjacentCount_zero (a : List ℕ) (ha : NonCoprimeChain a) :
    adjacentCount a = 0 := by sorry
