-- Prove2me | Theorems.hex_7f.hex_bb.Thm_TunnellMap_FreeInvolution_signOf_canonicalPoint
-- name    : TunnellMap.FreeInvolution.signOf_canonicalPoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T15:10:28.417216+00:00
-- url     : https://prove2.me/theorems/7fbb41eb-53c7-55ef-95a3-969d549ead5a
-- title:
--   Free Involution: sign Of canonical Point
-- statement:
--   The Free Involution construction uses the sign Of canonical Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/CanonicalSignLift.lean#L128-L137
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/CanonicalSignLift.lean#L128-L137

import Definitions.hex_a9.hex_c4.Def_TunnellMap_OrbitLift
import Definitions.hex_5b.hex_0a.Def_TunnellMap_ResidualTargetTest
import Definitions.hex_1c.hex_58.Def_TunnellMap_ComputableDirection
import Definitions.hex_36.hex_0c.Def_TunnellMap_CanonicalSignLift
set_option autoImplicit true
open TunnellMap
open TunnellMap.FreeInvolution
variable {X : Type*} (I : FreeInvolution X)
variable {K : Type*} [LinearOrder K]

theorem TunnellMap.FreeInvolution.signOf_canonicalPoint (key : X → K) (hkey : Function.Injective key)
    (x : X) : I.signOf key (I.canonicalPoint key x) = 1 := by sorry
