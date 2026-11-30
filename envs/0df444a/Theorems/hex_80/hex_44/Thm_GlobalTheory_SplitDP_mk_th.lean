-- Prove2me | Theorems.hex_80.hex_44.Thm_GlobalTheory_SplitDP_mk_th
-- name    : GlobalTheory.SplitDP.mk_th
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:07:24.782217+00:00
-- url     : https://prove2.me/theorems/8044f3eb-2091-5963-8056-f4e9fdbbe566
-- title:
--   Split DP: mk th
-- statement:
--   The Split DP construction uses the mk th property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDividedPowersSplitAugmentationExtension.lean#L146-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDividedPowersSplitAugmentationExtension.lean#L146-L151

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

theorem GlobalTheory.SplitDP.mk_th (x : P) :
    PowerSeries.mk (fun k ↦ th δ ε η k x) =
      PowerSeries.mk (fun k ↦ algebraMap B P (δ.dpow k (ε x))) *
        PowerSeries.mk (fun k ↦ η.dpow k (x - algebraMap B P (ε x))) := by sorry
