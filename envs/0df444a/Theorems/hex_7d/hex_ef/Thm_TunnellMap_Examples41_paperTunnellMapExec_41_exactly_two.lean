-- Prove2me | Theorems.hex_7d.hex_ef.Thm_TunnellMap_Examples41_paperTunnellMapExec_41_exactly_two
-- name    : TunnellMap.Examples41.paperTunnellMapExec_41_exactly_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:42:04.40323+00:00
-- url     : https://prove2.me/theorems/7defd19c-9fa0-587f-8fd5-efdf8a1f7f8e
-- title:
--   Examples41: paper Tunnell Map Exec 41 exactly two
-- statement:
--   **Exactly two preimages at `n = 41`.**  The assembled executable map is
--   two-to-one on the representations of `41`.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Fibres.lean#L30-L36
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Fibres.lean#L30-L36

import Definitions.hex_7a.hex_49.Def_TunnellMap_N41Matching
import Definitions.hex_e2.hex_22.Def_TunnellMap_N41Fibres
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA
set_option maxRecDepth 4000000
set_option maxHeartbeats 4000000

theorem TunnellMap.Examples41.paperTunnellMapExec_41_exactly_two (a : ARep 41) :
    ∃ p₁ p₂,
      p₁ ≠ p₂ ∧
      paperTunnellMapExec pos41 squarefree41 t1 p₁ = a ∧
      paperTunnellMapExec pos41 squarefree41 t1 p₂ = a ∧
      ∀ p, paperTunnellMapExec pos41 squarefree41 t1 p = a ↔ p = p₁ ∨ p = p₂ := by sorry
