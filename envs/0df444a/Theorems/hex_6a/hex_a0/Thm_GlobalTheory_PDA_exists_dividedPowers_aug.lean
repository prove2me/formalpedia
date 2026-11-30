-- Prove2me | Theorems.hex_6a.hex_a0.Thm_GlobalTheory_PDA_exists_dividedPowers_aug
-- name    : GlobalTheory.PDA.exists_dividedPowers_aug
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:10:06.221702+00:00
-- url     : https://prove2.me/theorems/6aa0569e-ebbf-51a7-87d1-ea119665e091
-- title:
--   PDA: exists divided Powers aug
-- statement:
--   The PDA construction uses the exists divided Powers aug property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDividedPowersDividedPowerPolyAlgebraAugIde.lean#L28-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDividedPowersDividedPowerPolyAlgebraAugIde.lean#L28-L47

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_66.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersAugmentationIdealStatement
import Definitions.hex_12.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersOfCompOnGeneratorsStatement
import Definitions.hex_f0.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersDividedPowerPolyAlgebraAugIde
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
open GlobalTheory GlobalTheory.PDA

theorem GlobalTheory.PDA.exists_dividedPowers_aug : ∀ (B : Type) [CommRing B] (Q : PDPoly B),
    ∃ η : DividedPowers Q.aug, ∀ n : ℕ, η.dpow n (Q.e 1) = Q.e n := by sorry
