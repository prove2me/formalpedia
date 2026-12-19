-- Prove2me | Theorems.hex_a9.hex_de.Thm_GlobalTheory_KZ_GammaZeroComm_cong_of_dvd
-- name    : GlobalTheory.KZ.GammaZeroComm.cong_of_dvd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T13:24:15.348153+00:00
-- url     : https://prove2.me/theorems/a9de90de-a9b0-54c2-8c18-223d337a5ac4
-- title:
--   Gamma Zero Comm: cong of dvd
-- statement:
--   The Gamma Zero Comm construction uses the cong of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GalBActCommGamma0CapGamma0LevelShimuraReciprocit.lean#L59-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GalBActCommGamma0CapGamma0LevelShimuraReciprocit.lean#L59-L70

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_68.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlMulToRingEquiv
import Definitions.hex_85.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpecialLinearGroupIntMapZmodSurjective
import Definitions.hex_94.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerPadicCompletionMapEvalDependsOnLevel
import Definitions.hex_88.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BettiFunctionSubMemOfColumnsCongr
import Definitions.hex_00.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntExponentCongrCyclotomicCharacter
import Definitions.hex_ef.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalBActCommGamma0CapGamma0LevelShimuraReciprocit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.GammaZeroComm

theorem GlobalTheory.KZ.GammaZeroComm.cong_of_dvd {M K : ℕ} (hK : K ∣ M) {e : ℤ} {γ γ₁ : SL(2, ℤ)}
    (h : (en γ 0 0 : ZMod M) = en γ₁ 0 0 ∧ (en γ 0 1 : ZMod M) = e * en γ₁ 0 1 ∧
      (e : ZMod M) * en γ 1 0 = en γ₁ 1 0 ∧ (en γ 1 1 : ZMod M) = en γ₁ 1 1) :
    (en γ 0 0 : ZMod K) = en γ₁ 0 0 ∧ (en γ 0 1 : ZMod K) = e * en γ₁ 0 1 ∧
      (e : ZMod K) * en γ 1 0 = en γ₁ 1 0 ∧ (en γ 1 1 : ZMod K) = en γ₁ 1 1 := by sorry
