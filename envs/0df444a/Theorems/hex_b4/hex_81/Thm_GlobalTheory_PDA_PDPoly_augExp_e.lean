-- Prove2me | Theorems.hex_b4.hex_81.Thm_GlobalTheory_PDA_PDPoly_augExp_e
-- name    : GlobalTheory.PDA.PDPoly.augExp_e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:05:44.214919+00:00
-- url     : https://prove2.me/theorems/b4813770-53e4-5bac-bb90-94d380e803f1
-- title:
--   PDPoly: aug Exp e
-- statement:
--   The PDPoly construction uses the aug Exp e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersAugmentationIdeal.lean#L230-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersAugmentationIdeal.lean#L230-L231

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

theorem GlobalTheory.PDA.PDPoly.augExp_e (Q : PDPoly B) (k : ℕ) : Q.augExp (Q.e k) = Q.expTerm k 1 := by sorry
