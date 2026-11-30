-- Prove2me | Theorems.hex_c8.hex_cc.Thm_P2M_Formalism_BasicNotions_Examples__ND_chain1_col_7aaab55c947a
-- name    : P2M_Formalism_BasicNotions_Examples__ND_chain1_col_7aaab55c947a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:33:53.61408+00:00
-- url     : https://prove2.me/theorems/c8ccc622-ac04-4b93-8c05-49859ce3df17
-- title:
--   P2 M Formalism Basic Notions Examples  ND chain1 col 7aaab55c947a: P2 M Formalism Basic Notions Examples  ND chain1 col 7aaab55c947a
-- statement:
--   The P2 M Formalism Basic Notions Examples  ND chain1 col 7aaab55c947a construction uses the P2 M Formalism Basic Notions Examples  ND chain1 col 7aaab55c947a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UnitDivisorGood.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UnitDivisorGood.lean#L25-L27

import Definitions.hex_82.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TrivialLocalDataRank
import Definitions.hex_04.hex_0d.Def_Formalism_CyclotomicNorms_StatementT
import Definitions.hex_0f.hex_51.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UnitDivisorGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.ND
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
variable (Tau : Type) [Fintype Tau]

theorem P2M_Formalism_BasicNotions_Examples__ND_chain1_col_7aaab55c947a (z : ℂ) : (chain1 Tau).col (fun _ _ => z) = fun _ _ => z := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«ND».«chain1_col» := P2M_Formalism_BasicNotions_Examples__ND_chain1_col_7aaab55c947a
