-- Prove2me | Theorems.hex_56.hex_d1.Thm_GlobalTheory_PDA_PDPoly_mem_aug_iff
-- name    : GlobalTheory.PDA.PDPoly.mem_aug_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:10:27.106875+00:00
-- url     : https://prove2.me/theorems/56d1580e-b05a-5ed5-a694-671019116c26
-- title:
--   PDPoly: mem aug iff
-- statement:
--   The PDPoly construction uses the mem aug iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersAugmentationIdeal.lean#L179-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersAugmentationIdeal.lean#L179-L202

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

theorem GlobalTheory.PDA.PDPoly.mem_aug_iff (Q : PDPoly B) (p : Q.P) : p ∈ Q.aug ↔ Q.e.repr p 0 = 0 := by sorry
