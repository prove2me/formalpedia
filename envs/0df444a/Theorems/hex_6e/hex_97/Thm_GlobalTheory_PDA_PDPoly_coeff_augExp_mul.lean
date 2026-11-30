-- Prove2me | Theorems.hex_6e.hex_97.Thm_GlobalTheory_PDA_PDPoly_coeff_augExp_mul
-- name    : GlobalTheory.PDA.PDPoly.coeff_augExp_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:10:17.440677+00:00
-- url     : https://prove2.me/theorems/6e979301-8422-516a-8f9a-f959531a44ea
-- title:
--   PDPoly: coeff aug Exp mul
-- statement:
--   The PDPoly construction uses the coeff aug Exp mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersAugmentationIdeal.lean#L269-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersAugmentationIdeal.lean#L269-L312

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

theorem GlobalTheory.PDA.PDPoly.coeff_augExp_mul (Q : PDPoly B) (a : Q.P) {x : Q.P} (hx : x ∈ Q.aug) (n : ℕ) :
    coeff n (Q.augExp (a * x)) = a ^ n * coeff n (Q.augExp x) := by sorry
