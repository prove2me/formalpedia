-- Prove2me | Theorems.hex_92.hex_73.Thm_GlobalTheory_T_fine_jacquet_length_one
-- name    : GlobalTheory.T.fine_jacquet_length_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:07:00.717903+00:00
-- url     : https://prove2.me/theorems/92736ed1-9c53-5677-adaa-56a407a99eb1
-- title:
--   T: fine jacquet length one
-- statement:
--   The T construction uses the fine jacquet length one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FineJacquetLengthOneStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FineJacquetLengthOneStatement.lean#L8-L9

import Mathlib
import Definitions.hex_a9.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FineJacquetLengthOne
import Definitions.hex_5e.hex_58.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_FineJacquetModules_SegDefs
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_8c.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FineJacquetLengthOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Seg
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fine_jacquet_length_one : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) (Δ : Segment k) (h : Δ.len = 1), FineJac Δ := by sorry
