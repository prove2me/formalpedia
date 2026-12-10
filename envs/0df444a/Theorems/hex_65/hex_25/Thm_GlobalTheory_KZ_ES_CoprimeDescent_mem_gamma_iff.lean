-- Prove2me | Theorems.hex_65.hex_25.Thm_GlobalTheory_KZ_ES_CoprimeDescent_mem_gamma_iff
-- name    : GlobalTheory.KZ.ES.CoprimeDescent.mem_gamma_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T14:35:59.401882+00:00
-- url     : https://prove2.me/theorems/652513d4-b0e5-5afa-a0f1-b9f10b6382aa
-- title:
--   Coprime Descent: mem gamma iff
-- statement:
--   The Coprime Descent construction uses the mem gamma iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ClassInvariantDescentCoprimeLevelModPow.lean#L156-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ClassInvariantDescentCoprimeLevelModPow.lean#L156-L160

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_85.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpecialLinearGroupIntMapZmodSurjective
import Definitions.hex_69.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitOfCocycleRightActionCharZero
import Definitions.hex_7f.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHomToKernelSqCentralExtensionSlTwoZModStatement
import Definitions.hex_4a.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JTranslatesLevelAndScalarModStatement
import Definitions.hex_f9.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ClassInvariantDescentCoprimeLevelModPow
import Theorems.hex_e5.hex_f2.Thm_GlobalTheory_ExpoModels_mem_gamma_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES GlobalTheory.KZ.ES.CoprimeDescent

theorem GlobalTheory.KZ.ES.CoprimeDescent.mem_gamma_iff {M : ℕ} {γ : SL(2, ℤ)} :
    γ ∈ CongruenceSubgroup.Gamma M ↔ ∀ i j, (M : ℤ) ∣ γ i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j := by sorry
