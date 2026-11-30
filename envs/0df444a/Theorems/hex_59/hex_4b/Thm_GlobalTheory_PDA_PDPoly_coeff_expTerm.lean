-- Prove2me | Theorems.hex_59.hex_4b.Thm_GlobalTheory_PDA_PDPoly_coeff_expTerm
-- name    : GlobalTheory.PDA.PDPoly.coeff_expTerm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T09:52:57.954532+00:00
-- url     : https://prove2.me/theorems/594bfb52-c583-4941-a9a5-6910cfb6d829
-- title:
--   PDPoly: coeff exp Term
-- statement:
--   The PDPoly construction uses the coeff exp Term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersAugmentationIdeal.lean#L124-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersAugmentationIdeal.lean#L124-L126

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

theorem GlobalTheory.PDA.PDPoly.coeff_expTerm (Q : PDPoly B) {k : ℕ} (hk : k ≠ 0) (b : B) (n : ℕ) :
    coeff n (Q.expTerm k b) = algebraMap B Q.P b ^ n * ((n.uniformBell k : Q.P) * Q.e (n * k)) := by sorry
