-- Prove2me | Theorems.hex_4d.hex_89.Thm_P2M_Formalism_BasicNotions_Examples__orderOf_iotaH_4b9a44854464
-- name    : P2M_Formalism_BasicNotions_Examples__orderOf_iotaH_4b9a44854464
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T03:45:45.55893+00:00
-- url     : https://prove2.me/theorems/4d89b520-cfee-4d48-8762-6d30b4730a3d
-- title:
--   P2 M Formalism Basic Notions Examples  order Of iota H 4b9a44854464: P2 M Formalism Basic Notions Examples  order Of iota H 4b9a44854464
-- statement:
--   The P2 M Formalism Basic Notions Examples  order Of iota H 4b9a44854464 construction uses the P2 M Formalism Basic Notions Examples  order Of iota H 4b9a44854464 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/GatAdd.lean#L24-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/GatAdd.lean#L24-L24

import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_20.hex_5e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatTies
import Definitions.hex_06.hex_23.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open Formalism.MainNotions.G Formalism.FrobeniusOrbits NumberField LevelValuationRings

theorem P2M_Formalism_BasicNotions_Examples__orderOf_iotaH_4b9a44854464 (φ : Formalism.HC.Frame) (h : φ.A) : orderOf (φ.iota h) = addOrderOf h := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«orderOf_iotaH» := P2M_Formalism_BasicNotions_Examples__orderOf_iotaH_4b9a44854464
