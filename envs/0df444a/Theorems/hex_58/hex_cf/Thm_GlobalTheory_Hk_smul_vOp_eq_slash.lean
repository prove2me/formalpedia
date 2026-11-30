-- Prove2me | Theorems.hex_58.hex_cf.Thm_GlobalTheory_Hk_smul_vOp_eq_slash
-- name    : GlobalTheory.Hk.smul_vOp_eq_slash
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:06:49.622277+00:00
-- url     : https://prove2.me/theorems/58cf6e53-b254-5873-93d1-a44c4b20ad67
-- title:
--   Hk: smul v Op eq slash
-- statement:
--   The Hk construction uses the smul v Op eq slash property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowSmulHeckeVOperatorExplicitEqSlashDiag.lean#L8-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowSmulHeckeVOperatorExplicitEqSlashDiag.lean#L8-L28

import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_48.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowSmulHeckeVOperatorExplicitEqSlashDiag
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
open GlobalTheory GlobalTheory.Hk

theorem GlobalTheory.Hk.smul_vOp_eq_slash (q : ℕ) (k : ℤ) (f : ℍ → ℂ) (hq : 0 < q) : (q : ℂ) ^ (k - 1) • vOp q f = f ∣[k] (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) (Matrix.GeneralLinearGroup.mkOfDetNeZero !![(q : ℚ), 0; 0, 1] (by simp [Matrix.det_fin_two_of]; exact_mod_cast hq.ne'))) := by sorry
