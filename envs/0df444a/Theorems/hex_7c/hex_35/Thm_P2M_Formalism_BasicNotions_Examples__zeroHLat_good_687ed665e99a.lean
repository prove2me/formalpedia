-- Prove2me | Theorems.hex_7c.hex_35.Thm_P2M_Formalism_BasicNotions_Examples__zeroHLat_good_687ed665e99a
-- name    : P2M_Formalism_BasicNotions_Examples__zeroHLat_good_687ed665e99a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:29:33.346382+00:00
-- url     : https://prove2.me/theorems/7c3538f9-5293-51bc-abf3-59eb2ae0cc95
-- title:
--   P2 M Formalism Basic Notions Examples  zero HLat good 687ed665e99a: P2 M Formalism Basic Notions Examples  zero HLat good 687ed665e99a
-- statement:
--   The P2 M Formalism Basic Notions Examples  zero HLat good 687ed665e99a construction uses the P2 M Formalism Basic Notions Examples  zero HLat good 687ed665e99a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExampleWeightMiddleEntries.lean#L294-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExampleWeightMiddleEntries.lean#L294-L299

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_08.hex_41.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleRanksRankComplement
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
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
open Formalism.BasicNotions NumberField
variable (Tau : Type) [Fintype Tau]
variable (T : ℕ) [hT : Fact T.Prime]
variable (K : Type) [Field K] [NumberField K] [StarRing K]

theorem P2M_Formalism_BasicNotions_Examples__zeroHLat_good_687ed665e99a : (zeroHLat K).Good := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«zeroHLat_good» := P2M_Formalism_BasicNotions_Examples__zeroHLat_good_687ed665e99a
