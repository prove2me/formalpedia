-- Prove2me | Theorems.hex_d7.hex_ba.Thm_P2M_Formalism_BasicNotions_Examples__iotaH_nsmul_be0ec465c564
-- name    : P2M_Formalism_BasicNotions_Examples__iotaH_nsmul_be0ec465c564
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:14:04.627466+00:00
-- url     : https://prove2.me/theorems/d7ba5cce-8376-5f53-882c-110e8a3cb297
-- title:
--   P2 M Formalism Basic Notions Examples  iota H nsmul be0ec465c564: P2 M Formalism Basic Notions Examples  iota H nsmul be0ec465c564
-- statement:
--   The P2 M Formalism Basic Notions Examples  iota H nsmul be0ec465c564 construction uses the P2 M Formalism Basic Notions Examples  iota H nsmul be0ec465c564 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/GatAdd.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/GatAdd.lean#L16-L17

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

theorem P2M_Formalism_BasicNotions_Examples__iotaH_nsmul_be0ec465c564 (φ : Formalism.HC.Frame) (t h : φ.A) (s : ℕ) :
    φ.iota (t + s • h) = φ.iota t * φ.iota h ^ s := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«iotaH_nsmul» := P2M_Formalism_BasicNotions_Examples__iotaH_nsmul_be0ec465c564
