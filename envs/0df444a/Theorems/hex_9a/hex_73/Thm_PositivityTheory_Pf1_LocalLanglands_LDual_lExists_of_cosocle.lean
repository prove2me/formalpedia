-- Prove2me | Theorems.hex_9a.hex_73.Thm_PositivityTheory_Pf1_LocalLanglands_LDual_lExists_of_cosocle
-- name    : PositivityTheory.Pf1.LocalLanglands.LDual.lExists_of_cosocle
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:13:35.322592+00:00
-- url     : https://prove2.me/theorems/9a73a258-6d35-5f3c-8a74-462d94c355bb
-- title:
--   LDual: l Exists of cosocle
-- statement:
--   The LDual construction uses the l Exists of cosocle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalLanglandsExistence/LanglandsDataDualGLOfCosocle.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalLanglandsExistence/LanglandsDataDualGLOfCosocle.lean#L10-L13

import Definitions.hex_f2.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsSideRest
import Definitions.hex_cb.hex_c6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_ExistsClassIsLSeg
import Definitions.hex_3f.hex_e1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_ExhaustionOfThree
import Definitions.hex_b1.hex_df.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_MultiProdCompInvTranspose
import Definitions.hex_26.hex_86.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_LanglandsDataDualGLOfCosocle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.LocLanglands
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.LocalLanglands PositivityTheory.Pf1.LocalLanglands.LDual

theorem PositivityTheory.Pf1.LocalLanglands.LDual.lExists_of_cosocle (hS : GlobalTheory.Published.StandardCosocleGL) :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k],
      ∀ 𝔪 : Multiset (Segment k), ∃ x : IrrGL k, IsL 𝔪 x.rep := by sorry
