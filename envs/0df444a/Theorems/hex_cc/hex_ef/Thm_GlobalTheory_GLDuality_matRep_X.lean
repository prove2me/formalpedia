-- Prove2me | Theorems.hex_cc.hex_ef.Thm_GlobalTheory_GLDuality_matRep_X
-- name    : GlobalTheory.GLDuality.matRep_X
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T10:12:22.385402+00:00
-- url     : https://prove2.me/theorems/ccef2c1b-115c-4daf-9e6c-ec82225b5ffc
-- title:
--   GLDuality: mat Rep X
-- statement:
--   The GLDuality construction uses the mat Rep X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IrreducibleDistinctUnitary.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IrreducibleDistinctUnitary.lean#L29-L31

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

theorem GlobalTheory.GLDuality.matRep_X {n n' : ℕ} (g : GL (Fin n) ℂ) (h : GL (Fin n') ℂ) (a : Fin n') (s : Fin n) :
    matRep n n' (g, h) (X (a, s)) = ∑ b, ∑ t, C (h b a * g t s) * X (b, t) := by sorry
