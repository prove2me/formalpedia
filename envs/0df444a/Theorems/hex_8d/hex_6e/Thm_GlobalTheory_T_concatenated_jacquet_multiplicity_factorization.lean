-- Prove2me | Theorems.hex_8d.hex_6e.Thm_GlobalTheory_T_concatenated_jacquet_multiplicity_factorization
-- name    : GlobalTheory.T.concatenated_jacquet_multiplicity_factorization
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T19:13:39.220828+00:00
-- url     : https://prove2.me/theorems/8d6ec9fc-88b9-5f62-80b8-3aef62cd13d9
-- title:
--   T: concatenated jacquet multiplicity factorization
-- statement:
--   The T construction uses the concatenated jacquet multiplicity factorization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConcatenatedJacquetMultiplicityFactorizationStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConcatenatedJacquetMultiplicityFactorizationStatement.lean#L8-L9

import Mathlib
import Definitions.hex_a4.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConcatenatedJacquetMultiplicityFactorization
import Definitions.hex_5e.hex_58.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_FineJacquetModules_SegDefs
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_cc.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConcatenatedJacquetMultiplicityFactorizationStatement
import Theorems.hex_5f.hex_f3.Thm_GlobalTheory_DefLift_AllPlus_jm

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

theorem GlobalTheory.T.concatenated_jacquet_multiplicity_factorization : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) {s N : ℕ} (c : Fin s → ℕ) (x : ∀ a, Fin (c a) → IrrGL k) (hpos : ∀ a, 0 < ∑ i, (x a i).1) (hcat : ∑ i, (concat c x i).1 = N) {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V) (hs : IsSmooth π) (hfl : HasFiniteLength π), 1 ≤ jm (concat c x) hcat π → ∃ (σ : Fin s → IrrGL k) (hσ : ∑ a, (σ a).1 = N), (∀ a, (σ a).1 = ∑ i, (x a i).1) ∧ 1 ≤ jm σ hσ π := by sorry
