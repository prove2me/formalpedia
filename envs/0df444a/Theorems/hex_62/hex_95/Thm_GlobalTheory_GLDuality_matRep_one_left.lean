-- Prove2me | Theorems.hex_62.hex_95.Thm_GlobalTheory_GLDuality_matRep_one_left
-- name    : GlobalTheory.GLDuality.matRep_one_left
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:46:54.124055+00:00
-- url     : https://prove2.me/theorems/62953392-2806-46c2-b227-001608b60639
-- title:
--   GLDuality: mat Rep one left
-- statement:
--   The GLDuality construction uses the mat Rep one left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IrreducibleDistinctUnitary.lean#L50-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IrreducibleDistinctUnitary.lean#L50-L57

import Mathlib
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_41.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIrreducibleSmallRepUnitary
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNeZeroMapEqZeroOfWeightNe
import Definitions.hex_5f.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntertwiningGlOfUnitary
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IrreducibleDistinctUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility GlobalTheory.Branching
open scoped DirectSum TensorProduct Kronecker Matrix
noncomputable section
open GlobalTheory GlobalTheory.GLDuality

theorem GlobalTheory.GLDuality.matRep_one_left {n n' : ℕ} (h : GL (Fin n') ℂ) (f : MvPolynomial (Fin n' × Fin n) ℂ) :
    matRep n n' (1, h) f = rowAct ℂ (h : Matrix (Fin n') (Fin n') ℂ)ᵀ f := by sorry
