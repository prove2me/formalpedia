-- Prove2me | Theorems.hex_9a.hex_c7.Thm_GlobalTheory_Hk_CommTD_conj_cong
-- name    : GlobalTheory.Hk.CommTD.conj_cong
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:08:11.530941+00:00
-- url     : https://prove2.me/theorems/9ac768cf-d970-5a23-a328-65dcb9a7d294
-- title:
--   Comm TD: conj cong
-- statement:
--   The Comm TD construction uses the conj cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeOperatorCommutesDiamond.lean#L111-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeOperatorCommutesDiamond.lean#L111-L126

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_39.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulOfDetZero
import Definitions.hex_54.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommutesDiamond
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
noncomputable section
open GlobalTheory GlobalTheory.Hk GlobalTheory.Hk.CommTD

theorem GlobalTheory.Hk.CommTD.conj_cong {N l : ℕ} (ρ : SL(2, ℤ)) (hρ : ((ρ 1 0 : ℤ) : ZMod (N * l)) = 0)
    (m : Matrix (Fin 2) (Fin 2) ℤ) (h10 : ((m 1 0 : ℤ) : ZMod (N * l)) = 0)
    (h00 : ((m 0 0 : ℤ) : ZMod N) = 1) :
    (((ρ.1 * m * (ρ⁻¹).1) 1 0 : ℤ) : ZMod (N * l)) = 0 ∧
      (((ρ.1 * m * (ρ⁻¹).1) 0 0 : ℤ) : ZMod N) = 1 := by sorry
