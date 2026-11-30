-- Prove2me | Theorems.hex_80.hex_59.Thm_TunnellMap_Examples41_completeFibreTable41_targets
-- name    : TunnellMap.Examples41.completeFibreTable41_targets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:47:57.982129+00:00
-- url     : https://prove2.me/theorems/805908bf-c7d5-5609-a2fa-00ec1b6b13e4
-- title:
--   Examples41: complete Fibre Table41 targets
-- statement:
--   The sixteen target rows are exactly the exhaustive `A_41` roster.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41TotalMap.lean#L118-L120
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41TotalMap.lean#L118-L120

import Definitions.hex_e2.hex_22.Def_TunnellMap_N41Fibres
import Definitions.hex_7a.hex_b4.Def_TunnellMap_FallbackFreeMap
import Definitions.hex_67.hex_36.Def_TunnellMap_N41TotalMap
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA

theorem TunnellMap.Examples41.completeFibreTable41_targets :
    completeFibreTableTargets41.Perm ((aRepList 41).map Subtype.val) := by sorry
