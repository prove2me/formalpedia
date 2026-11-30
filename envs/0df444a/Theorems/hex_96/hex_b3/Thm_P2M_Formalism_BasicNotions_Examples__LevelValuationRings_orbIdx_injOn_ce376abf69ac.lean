-- Prove2me | Theorems.hex_96.hex_b3.Thm_P2M_Formalism_BasicNotions_Examples__LevelValuationRings_orbIdx_injOn_ce376abf69ac
-- name    : P2M_Formalism_BasicNotions_Examples__LevelValuationRings_orbIdx_injOn_ce376abf69ac
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T03:32:15.341308+00:00
-- url     : https://prove2.me/theorems/96b307f7-5d60-46eb-a512-0e6a1a7f8c54
-- title:
--   P2 M Formalism Basic Notions Examples  Level Valuation Rings orb Idx inj On ce376abf69ac: P2 M Formalism Basic Notions Examples  Level Valuation Rings orb Idx inj On ce376abf69ac
-- statement:
--   The P2 M Formalism Basic Notions Examples  Level Valuation Rings orb Idx inj On ce376abf69ac construction uses the P2 M Formalism Basic Notions Examples  Level Valuation Rings orb Idx inj On ce376abf69ac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/GatTies.lean#L79-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/GatTies.lean#L79-L82

import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_5f.hex_3c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatSetting
import Definitions.hex_20.hex_5e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatTies
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.LevelValuationRings
open Formalism.MainNotions.G Formalism.FrobeniusOrbits NumberField QuadraticAlgebra
variable {G : Type} [Group G] [Finite G] (g : G)

theorem P2M_Formalism_BasicNotions_Examples__LevelValuationRings_orbIdx_injOn_ce376abf69ac (T : Set G) (hT : Set.InjOn (fun x => (QuotientGroup.mk x : Quo g)) T) :
    Set.InjOn (orbIdx g) T := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«LevelValuationRings».«orbIdx_injOn» := P2M_Formalism_BasicNotions_Examples__LevelValuationRings_orbIdx_injOn_ce376abf69ac
