-- Prove2me | Theorems.hex_b0.hex_9f.Thm_GlobalTheory_KZ_ES_CoprimeDescent_sl_root
-- name    : GlobalTheory.KZ.ES.CoprimeDescent.sl_root
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T14:39:26.943738+00:00
-- url     : https://prove2.me/theorems/b09fa680-b4ae-5492-b8ba-38fb0f499bb6
-- title:
--   Coprime Descent: sl root
-- statement:
--   The Coprime Descent construction uses the sl root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ClassInvariantDescentCoprimeLevelModPow.lean#L228-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ClassInvariantDescentCoprimeLevelModPow.lean#L228-L233

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_85.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpecialLinearGroupIntMapZmodSurjective
import Definitions.hex_69.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitOfCocycleRightActionCharZero
import Definitions.hex_7f.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHomToKernelSqCentralExtensionSlTwoZModStatement
import Definitions.hex_4a.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JTranslatesLevelAndScalarModStatement
import Definitions.hex_f9.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ClassInvariantDescentCoprimeLevelModPow
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}

theorem GlobalTheory.KZ.ES.CoprimeDescent.sl_root [IsAlgClosed Ω] (X : Tower Ω ε) {m : ℕ} (hm : 0 < m) {a : X.K} (ha : a ^ m = 1) (g : GQ) :
    X.sl g a = a := by sorry
