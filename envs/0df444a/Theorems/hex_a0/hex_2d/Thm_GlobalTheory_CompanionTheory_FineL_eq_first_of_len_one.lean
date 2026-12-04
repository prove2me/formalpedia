-- Prove2me | Theorems.hex_a0.hex_2d.Thm_GlobalTheory_CompanionTheory_FineL_eq_first_of_len_one
-- name    : GlobalTheory.CompanionTheory.FineL.eq_first_of_len_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:40:39.937374+00:00
-- url     : https://prove2.me/theorems/a02d9764-9296-5b3e-b91c-552d4a3a24a1
-- title:
--   Fine L: eq first of len one
-- statement:
--   The Fine L construction uses the eq first of len one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SegmentRepJacquetWordMultiplicity.lean#L82-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SegmentRepJacquetWordMultiplicity.lean#L82-L84

import Mathlib
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_ba.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientProductIrreducibleStatement
import Definitions.hex_a9.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalJacquetSubquotientAtMostOneNonemptyBlock
import Definitions.hex_61.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentRepJacquetWordMultiplicity
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FineL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.FineL.eq_first_of_len_one {Δ : Segment k} (hl : Δ.len = 1) {x : IrrGL k} (h : IsLSeg Δ x.rep) : x = Δ.first := by sorry
