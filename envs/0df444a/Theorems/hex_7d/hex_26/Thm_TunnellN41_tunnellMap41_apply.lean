-- Prove2me | Theorems.hex_7d.hex_26.Thm_TunnellN41_tunnellMap41_apply
-- name    : TunnellN41.tunnellMap41_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:10:21.052266+00:00
-- url     : https://prove2.me/theorems/7d26e019-a2f5-5342-bc7f-fb4d013f1ca6
-- title:
--   Tunnell N41: tunnell Map41 apply
-- statement:
--   The Tunnell N41 construction uses the tunnell Map41 apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/Palomar/EntryB/Solution.lean#L84-L87
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/Palomar/EntryB/Solution.lean#L84-L87

import Definitions.hex_67.hex_36.Def_TunnellMap_N41TotalMap
import Definitions.hex_9e.hex_03.Def_Palomar_EntryB_Solution
set_option autoImplicit true
open TunnellN41
open TunnellMap TunnellMap.Examples41

theorem TunnellN41.tunnellMap41_apply (p : BRep 41) :
    tunnellMap41 p =
      (aEquiv 41).symm
        (TunnellMap.Examples41.tunnellMapTotal41 (bEquiv 41 p)) := by sorry
