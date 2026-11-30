-- Prove2me | Theorems.hex_77.hex_55.Thm_P2M_Formalism_BasicNotions_Examples__LevelValuationRings_of_cls_q_6d1a0f66dd5d
-- name    : P2M_Formalism_BasicNotions_Examples__LevelValuationRings_of_cls_q_6d1a0f66dd5d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:56:28.378047+00:00
-- url     : https://prove2.me/theorems/77553eed-22aa-4a0f-af33-da48f0ade089
-- title:
--   P2 M Formalism Basic Notions Examples  Level Valuation Rings of cls q 6d1a0f66dd5d: P2 M Formalism Basic Notions Examples  Level Valuation Rings of cls q 6d1a0f66dd5d
-- statement:
--   The P2 M Formalism Basic Notions Examples  Level Valuation Rings of cls q 6d1a0f66dd5d construction uses the P2 M Formalism Basic Notions Examples  Level Valuation Rings of cls q 6d1a0f66dd5d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/GatTies.lean#L112-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/GatTies.lean#L112-L114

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
variable {R : Ranks} (H : Host R) (p : ℕ)

theorem P2M_Formalism_BasicNotions_Examples__LevelValuationRings_of_cls_q_6d1a0f66dd5d (hp : p.Prime) (h : H.cls p = .inertClass) : jacobiSym (-(H.q : ℤ)) p ≠ 1 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«LevelValuationRings».«of_cls_q» := P2M_Formalism_BasicNotions_Examples__LevelValuationRings_of_cls_q_6d1a0f66dd5d
