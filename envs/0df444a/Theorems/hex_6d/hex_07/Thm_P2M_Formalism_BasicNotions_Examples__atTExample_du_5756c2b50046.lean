-- Prove2me | Theorems.hex_6d.hex_07.Thm_P2M_Formalism_BasicNotions_Examples__atTExample_du_5756c2b50046
-- name    : P2M_Formalism_BasicNotions_Examples__atTExample_du_5756c2b50046
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:55:31.319056+00:00
-- url     : https://prove2.me/theorems/6d0739d0-1182-43be-af6d-368ad18e92b3
-- title:
--   P2 M Formalism Basic Notions Examples  at TExample du 5756c2b50046: P2 M Formalism Basic Notions Examples  at TExample du 5756c2b50046
-- statement:
--   The P2 M Formalism Basic Notions Examples  at TExample du 5756c2b50046 construction uses the P2 M Formalism Basic Notions Examples  at TExample du 5756c2b50046 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExampleWeightMiddleEntries.lean#L271-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExampleWeightMiddleEntries.lean#L271-L272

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

theorem P2M_Formalism_BasicNotions_Examples__atTExample_du_5756c2b50046 (Dst : ℝ) (hD : 0 < Dst) : (atTExample Tau T Dst hD).du = 0 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«atTExample_du» := P2M_Formalism_BasicNotions_Examples__atTExample_du_5756c2b50046
