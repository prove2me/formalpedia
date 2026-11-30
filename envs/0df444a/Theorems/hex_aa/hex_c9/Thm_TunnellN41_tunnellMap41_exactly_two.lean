-- Prove2me | Theorems.hex_aa.hex_c9.Thm_TunnellN41_tunnellMap41_exactly_two
-- name    : TunnellN41.tunnellMap41_exactly_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:52:05.60294+00:00
-- url     : https://prove2.me/theorems/aac995c9-3d15-5921-99a2-46ecd0b671a7
-- title:
--   Tunnell N41: tunnell Map41 exactly two
-- statement:
--   **Every target of `A₄₁` has exactly two preimages in `B₄₁`.**
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/Palomar/EntryB/Solution.lean#L90-L118
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/Palomar/EntryB/Solution.lean#L90-L118

import Definitions.hex_67.hex_36.Def_TunnellMap_N41TotalMap
import Definitions.hex_9e.hex_03.Def_Palomar_EntryB_Solution
set_option autoImplicit true
open TunnellN41
open TunnellMap TunnellMap.Examples41

theorem TunnellN41.tunnellMap41_exactly_two (a : ARep 41) :
    ∃ p₁ p₂ : BRep 41,
      p₁ ≠ p₂ ∧
      tunnellMap41 p₁ = a ∧
      tunnellMap41 p₂ = a ∧
      ∀ p, tunnellMap41 p = a ↔ p = p₁ ∨ p = p₂ := by sorry
