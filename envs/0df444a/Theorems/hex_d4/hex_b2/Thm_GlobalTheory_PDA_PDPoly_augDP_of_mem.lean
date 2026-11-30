-- Prove2me | Theorems.hex_d4.hex_b2.Thm_GlobalTheory_PDA_PDPoly_augDP_of_mem
-- name    : GlobalTheory.PDA.PDPoly.augDP_of_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:10:13.111083+00:00
-- url     : https://prove2.me/theorems/d4b2c38d-f1e0-55b5-9b00-5e43d8ed9a74
-- title:
--   PDPoly: aug DP of mem
-- statement:
--   The PDPoly construction uses the aug DP of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersAugmentationIdeal.lean#L314-L316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersAugmentationIdeal.lean#L314-L316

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

theorem GlobalTheory.PDA.PDPoly.augDP_of_mem (Q : PDPoly B) {x : Q.P} (hx : x ∈ Q.aug) (n : ℕ) :
    Q.augDP n x = coeff n (Q.augExp x) := by sorry
