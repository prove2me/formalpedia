-- Prove2me | Theorems.hex_88.hex_d7.Thm_GlobalTheory_T_inner_fockOmegaAction_adjoint_lines
-- name    : GlobalTheory.T.inner_fockOmegaAction_adjoint_lines
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:38:34.60708+00:00
-- url     : https://prove2.me/theorems/88d74c32-467d-5f3e-be75-4e70cb03b0db
-- title:
--   T: inner fock Omega Action adjoint lines
-- statement:
--   The T construction uses the inner fock Omega Action adjoint lines property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InnerFockOmegaActionAdjointLinesStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InnerFockOmegaActionAdjointLinesStatement.lean#L7-L8

import Mathlib
import Definitions.hex_32.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InnerFockOmegaActionAdjointLines
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_9c.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InnerFockOmegaActionAdjointLinesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.inner_fockOmegaAction_adjoint_lines : ∀ (p q r s : ℕ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ι : Pol p q r s →ₗ[ℂ] H), IsFockIP ι → ∀ (Z : Matrix (Ln p q r s) (Ln p q r s) ℂ) (P Q : Pol p q r s), inner ℂ (ι (omAct p q r s Z P)) (ι Q) = inner ℂ (ι P) (ι (omAct p q r s (Matrix.kroneckerMap (· * ·) (Jm p q) (Jm r s) * Z.conjTranspose * Matrix.kroneckerMap (· * ·) (Jm p q) (Jm r s)) Q)) := by sorry
