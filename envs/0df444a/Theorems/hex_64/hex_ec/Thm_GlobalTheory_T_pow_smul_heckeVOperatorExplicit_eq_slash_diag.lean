-- Prove2me | Theorems.hex_64.hex_ec.Thm_GlobalTheory_T_pow_smul_heckeVOperatorExplicit_eq_slash_diag
-- name    : GlobalTheory.T.pow_smul_heckeVOperatorExplicit_eq_slash_diag
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:15:18.242742+00:00
-- url     : https://prove2.me/theorems/64ecada0-86e2-52b6-a15d-09c3b3d1dbcb
-- title:
--   T: pow smul hecke VOperator Explicit eq slash diag
-- statement:
--   The T construction uses the pow smul hecke VOperator Explicit eq slash diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowSmulHeckeVOperatorExplicitEqSlashDiagStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowSmulHeckeVOperatorExplicitEqSlashDiagStatement.lean#L7-L8

import Mathlib
import Definitions.hex_48.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowSmulHeckeVOperatorExplicitEqSlashDiag
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_aa.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowSmulHeckeVOperatorExplicitEqSlashDiagStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.pow_smul_heckeVOperatorExplicit_eq_slash_diag : ∀ (q : ℕ) (k : ℤ) (f : ℍ → ℂ) (hq : 0 < q), (q : ℂ) ^ (k - 1) • GlobalTheory.Hk.vOp q f = f ∣[k] (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) (Matrix.GeneralLinearGroup.mkOfDetNeZero !![(q : ℚ), 0; 0, 1] (by simp [Matrix.det_fin_two_of]; exact_mod_cast hq.ne'))) := by sorry
