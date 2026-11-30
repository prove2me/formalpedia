-- Prove2me | Theorems.hex_65.hex_e1.Thm_TunnellMap_Examples5_isEmpty_bResidual5
-- name    : TunnellMap.Examples5.isEmpty_bResidual5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:06:14.699914+00:00
-- url     : https://prove2.me/theorems/65e10244-0a93-55b7-86fd-374dd3434b79
-- title:
--   Examples5: is Empty b Residual5
-- statement:
--   There is no residual source at `n = 5` either.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/Examples5.lean#L73-L74
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/Examples5.lean#L73-L74

import Definitions.hex_7a.hex_b4.Def_TunnellMap_FallbackFreeMap
import Definitions.hex_33.hex_c8.Def_TunnellMap_ComputableCounting
import Definitions.hex_e3.hex_8d.Def_TunnellMap_Examples5
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples5

theorem TunnellMap.Examples5.isEmpty_bResidual5 : IsEmpty (BResidual 5) := by sorry
