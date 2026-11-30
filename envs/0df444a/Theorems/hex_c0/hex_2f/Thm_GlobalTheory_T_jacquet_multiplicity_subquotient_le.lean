-- Prove2me | Theorems.hex_c0.hex_2f.Thm_GlobalTheory_T_jacquet_multiplicity_subquotient_le
-- name    : GlobalTheory.T.jacquet_multiplicity_subquotient_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:10:02.52241+00:00
-- url     : https://prove2.me/theorems/c02f7472-05b6-533c-ae57-9bf6a3e067e4
-- title:
--   T: jacquet multiplicity subquotient le
-- statement:
--   The T construction uses the jacquet multiplicity subquotient le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetMultiplicitySubquotientLeStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetMultiplicitySubquotientLeStatement.lean#L8-L9

import Mathlib
import Definitions.hex_18.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicitySubquotientLe
import Definitions.hex_5e.hex_58.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_FineJacquetModules_SegDefs
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_b6.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicitySubquotientLeStatement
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

theorem GlobalTheory.T.jacquet_multiplicity_subquotient_le : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {h N : ℕ} (y : Fin h → IrrGL k) (hy : ∑ a, (y a).1 = N) {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (GL (Fin N) k) V) (P : Representation ℂ (GL (Fin N) k) W) (hP : IsSmooth P) (h : IsSubquotient π P), jm y hy π ≤ jm y hy P := by sorry
