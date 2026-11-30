-- Prove2me | Theorems.hex_bf.hex_b0.Thm_P2M_Formalism_BasicNotions_Examples__toyZeroLatticeDatum_Nu_rank_eq_zero_0ebfb91a62bd
-- name    : P2M_Formalism_BasicNotions_Examples__toyZeroLatticeDatum_Nu_rank_eq_zero_0ebfb91a62bd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:55:09.482918+00:00
-- url     : https://prove2.me/theorems/bfb0f942-3531-4848-b97b-0a9187a1c625
-- title:
--   P2 M Formalism Basic Notions Examples  toy Zero Lattice Datum Nu rank eq zero 0ebfb91a62bd: P2 M Formalism Basic Notions Examples  toy Zero Lattice Datum Nu rank eq zero 0ebfb91a62bd
-- statement:
--   The P2 M Formalism Basic Notions Examples  toy Zero Lattice Datum Nu rank eq zero 0ebfb91a62bd construction uses the P2 M Formalism Basic Notions Examples  toy Zero Lattice Datum Nu rank eq zero 0ebfb91a62bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExampleWeightMiddleEntries.lean#L325-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExampleWeightMiddleEntries.lean#L325-L325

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

theorem P2M_Formalism_BasicNotions_Examples__toyZeroLatticeDatum_Nu_rank_eq_zero_0ebfb91a62bd (u : Unit) : ((toyZeroLatticeDatum K).Nu u).rank = 0 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«toyZeroLatticeDatum_Nu_rank_eq_zero» := P2M_Formalism_BasicNotions_Examples__toyZeroLatticeDatum_Nu_rank_eq_zero_0ebfb91a62bd
