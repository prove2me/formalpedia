-- Prove2me | Theorems.hex_63.hex_66.Thm_GlobalTheory_PDA_PDPoly_e_pow
-- name    : GlobalTheory.PDA.PDPoly.e_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:10:20.826246+00:00
-- url     : https://prove2.me/theorems/636643bd-ffcf-5a55-8ea7-b76a54d90428
-- title:
--   PDPoly: e pow
-- statement:
--   The PDPoly construction uses the e pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersAugmentationIdeal.lean#L219-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersAugmentationIdeal.lean#L219-L228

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

theorem GlobalTheory.PDA.PDPoly.e_pow (Q : PDPoly B) {m : ℕ} (hm : m ≠ 0) (n : ℕ) :
    Q.e m ^ n = ((n.factorial * n.uniformBell m : ℕ) : Q.P) * Q.e (n * m) := by sorry
