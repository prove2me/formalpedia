-- Prove2me | Theorems.hex_61.hex_5c.Thm_GlobalTheory_SplitDP_mem_ext_iff
-- name    : GlobalTheory.SplitDP.mem_ext_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:35:50.364716+00:00
-- url     : https://prove2.me/theorems/615c81cb-2d60-5069-a39c-e92719b8d198
-- title:
--   Split DP: mem ext iff
-- statement:
--   The Split DP construction uses the mem ext iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDividedPowersSplitAugmentationExtension.lean#L80-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDividedPowersSplitAugmentationExtension.lean#L80-L94

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_12.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersOfCompOnGeneratorsStatement
import Definitions.hex_49.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedPowersSplitAugmentationExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SplitDP
open Finset
variable {B : Type} [CommRing B] {J : Ideal B} {P : Type} [CommRing P] [Algebra B P]
  {𝔞 : Ideal P}
variable {δ : DividedPowers J} {ε : P →ₐ[B] B} {η : DividedPowers 𝔞}

theorem GlobalTheory.SplitDP.mem_ext_iff (h𝔞 : ∀ p, p ∈ 𝔞 ↔ ε p = 0) (x : P) :
    x ∈ J.map (algebraMap B P) ⊔ 𝔞 ↔ ε x ∈ J := by sorry
