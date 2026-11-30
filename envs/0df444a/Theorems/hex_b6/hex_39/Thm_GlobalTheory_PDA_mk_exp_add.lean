-- Prove2me | Theorems.hex_b6.hex_39.Thm_GlobalTheory_PDA_mk_exp_add
-- name    : GlobalTheory.PDA.mk_exp_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:10:17.406881+00:00
-- url     : https://prove2.me/theorems/b639dda2-b5f0-5936-be92-624add19c3de
-- title:
--   PDA: mk exp add
-- statement:
--   The PDA construction uses the mk exp add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersAugmentationIdeal.lean#L80-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersAugmentationIdeal.lean#L80-L90

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_5d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersAugmentationIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers
open GlobalTheory GlobalTheory.PDA
variable {B : Type} [CommRing B]
open PowerSeries Finset

theorem GlobalTheory.PDA.mk_exp_add {R : Type} [CommRing R] (u : ℕ → R)
    (hu : ∀ m n, u m * u n = ((m + n).choose m : R) * u (m + n)) (a b : R) :
    PowerSeries.mk (fun n ↦ (a + b) ^ n * u n) =
      PowerSeries.mk (fun n ↦ a ^ n * u n) * PowerSeries.mk (fun n ↦ b ^ n * u n) := by sorry
