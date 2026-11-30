-- Prove2me | Theorems.hex_aa.hex_50.Thm_GlobalTheory_PDA_PDPoly_expTerm_of_ne
-- name    : GlobalTheory.PDA.PDPoly.expTerm_of_ne
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:05:43.611984+00:00
-- url     : https://prove2.me/theorems/aa507796-c39a-5f3c-bcc7-ff4155f57e15
-- title:
--   PDPoly: exp Term of ne
-- statement:
--   The PDPoly construction uses the exp Term of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersAugmentationIdeal.lean#L120-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersAugmentationIdeal.lean#L120-L122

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

theorem GlobalTheory.PDA.PDPoly.expTerm_of_ne (Q : PDPoly B) {k : ℕ} (hk : k ≠ 0) (b : B) :
    Q.expTerm k b = PowerSeries.mk fun n ↦ algebraMap B Q.P b ^ n * ((n.uniformBell k : Q.P) * Q.e (n * k)) := by sorry
