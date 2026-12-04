-- Prove2me | Theorems.hex_a7.hex_f4.Thm_GlobalTheory_LowIrr_rowOp_diag_monomial
-- name    : GlobalTheory.LowIrr.rowOp_diag_monomial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:47:41.204481+00:00
-- url     : https://prove2.me/theorems/a7f45515-b047-52dd-9a19-2d8a1f81a2f8
-- title:
--   Low Irr: row Op diag monomial
-- statement:
--   The Low Irr construction uses the row Op diag monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsJointHighest.lean#L29-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsJointHighest.lean#L29-L35

import Mathlib
import Definitions.hex_b9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EabIsKCInr
import Definitions.hex_0f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsJointIntEigenvectorOfStable
import Definitions.hex_84.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJointHighest
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions.TH
open GlobalTheory GlobalTheory.LowIrr

theorem GlobalTheory.LowIrr.rowOp_diag_monomial {σ I J : Type*} [Fintype J] (z : I × J → σ) (c : I) (s : σ →₀ ℕ)
    (a : ℂ) : GlobalTheory.Capelli.rowOp ℂ z c c (monomial s a) =
      (((∑ k, s (z (c, k)) : ℕ) : ℤ) : ℂ) • monomial s a := by sorry
