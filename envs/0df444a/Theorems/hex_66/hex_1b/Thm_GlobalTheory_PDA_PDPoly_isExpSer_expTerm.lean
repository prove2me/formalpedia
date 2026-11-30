-- Prove2me | Theorems.hex_66.hex_1b.Thm_GlobalTheory_PDA_PDPoly_isExpSer_expTerm
-- name    : GlobalTheory.PDA.PDPoly.isExpSer_expTerm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:10:25.107613+00:00
-- url     : https://prove2.me/theorems/661b1005-a427-5950-b4ce-4be06749ba6c
-- title:
--   PDPoly: is Exp Ser exp Term
-- statement:
--   The PDPoly construction uses the is Exp Ser exp Term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersAugmentationIdeal.lean#L153-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersAugmentationIdeal.lean#L153-L162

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

theorem GlobalTheory.PDA.PDPoly.isExpSer_expTerm (Q : PDPoly B) (k : ℕ) (b : B) : IsExpSer (Q.expTerm k b) := by sorry
