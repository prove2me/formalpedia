-- Prove2me | Theorems.hex_8d.hex_4a.Thm_GlobalTheory_PDA_PDPoly_expSeq_mul
-- name    : GlobalTheory.PDA.PDPoly.expSeq_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:06:56.467213+00:00
-- url     : https://prove2.me/theorems/8d4a1756-b64f-471e-a1b8-531949b0131d
-- title:
--   PDPoly: exp Seq mul
-- statement:
--   The PDPoly construction uses the exp Seq mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersAugmentationIdeal.lean#L128-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersAugmentationIdeal.lean#L128-L135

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

theorem GlobalTheory.PDA.PDPoly.expSeq_mul (Q : PDPoly B) {k : ℕ} (hk : k ≠ 0) (m n : ℕ) :
    (m.uniformBell k : Q.P) * Q.e (m * k) * ((n.uniformBell k : Q.P) * Q.e (n * k)) =
      ((m + n).choose m : Q.P) * ((m + n).uniformBell k * Q.e ((m + n) * k)) := by sorry
