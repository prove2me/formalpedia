-- Prove2me | Theorems.hex_a3.hex_c8.Thm_GlobalTheory_PDA_PDPoly_isExpSer_augExp
-- name    : GlobalTheory.PDA.PDPoly.isExpSer_augExp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:05:21.930597+00:00
-- url     : https://prove2.me/theorems/a3c85600-0c63-5eb8-8211-2a12e2efca53
-- title:
--   PDPoly: is Exp Ser aug Exp
-- statement:
--   The PDPoly construction uses the is Exp Ser aug Exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersAugmentationIdeal.lean#L167-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersAugmentationIdeal.lean#L167-L167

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

theorem GlobalTheory.PDA.PDPoly.isExpSer_augExp (Q : PDPoly B) (p : Q.P) : IsExpSer (Q.augExp p) := by sorry
