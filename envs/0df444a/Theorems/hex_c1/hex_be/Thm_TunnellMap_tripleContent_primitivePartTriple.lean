-- Prove2me | Theorems.hex_c1.hex_be.Thm_TunnellMap_tripleContent_primitivePartTriple
-- name    : TunnellMap.tripleContent_primitivePartTriple
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T13:55:42.427372+00:00
-- url     : https://prove2.me/theorems/c1be5a15-2fd8-54fd-bcae-c7828536013f
-- title:
--   Tunnell Map: triple Content primitive Part Triple
-- statement:
--   The Tunnell Map construction uses the triple Content primitive Part Triple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/PrimitiveDirection.lean#L169-L173
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/PrimitiveDirection.lean#L169-L173

import Definitions.hex_45.hex_ea.Def_TunnellMap_AffineLattice
import Definitions.hex_a4.hex_52.Def_TunnellMap_Antipodal
import Definitions.hex_a4.hex_0b.Def_TunnellMap_PrimitiveDirection
set_option autoImplicit true
open TunnellMap
open Polynomial

theorem TunnellMap.tripleContent_primitivePartTriple (v : Triple) :
    tripleContent (primitivePartTriple v) = 1 := by sorry
