-- Prove2me | Theorems.hex_a9.hex_8b.Thm_P2M_Formalism_BasicNotions_Examples__injOn_tau1P_81d3452dae40
-- name    : P2M_Formalism_BasicNotions_Examples__injOn_tau1P_81d3452dae40
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:22:49.37751+00:00
-- url     : https://prove2.me/theorems/a98ba49d-2df9-5867-9023-a00a92126653
-- title:
--   P2 M Formalism Basic Notions Examples  inj On tau1 P 81d3452dae40: P2 M Formalism Basic Notions Examples  inj On tau1 P 81d3452dae40
-- statement:
--   The P2 M Formalism Basic Notions Examples  inj On tau1 P 81d3452dae40 construction uses the P2 M Formalism Basic Notions Examples  inj On tau1 P 81d3452dae40 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/GatAdd.lean#L52-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/GatAdd.lean#L52-L63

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
variable (D : D7) {p : ℕ}

theorem P2M_Formalism_BasicNotions_Examples__injOn_tau1P_81d3452dae40 (S : Served D.host p) (B : Set (HH D))
    (hB : ∀ t ∈ B, ∀ t' ∈ B, ∀ i : ℕ, t' = t + i • hP D p → t' = t) :
    Set.InjOn (fun x => (QuotientGroup.mk x : Quo (gPsi S))) (tau1P D.R.toFrame '' B) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«injOn_tau1P» := P2M_Formalism_BasicNotions_Examples__injOn_tau1P_81d3452dae40
