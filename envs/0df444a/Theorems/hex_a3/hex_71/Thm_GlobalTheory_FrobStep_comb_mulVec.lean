-- Prove2me | Theorems.hex_a3.hex_71.Thm_GlobalTheory_FrobStep_comb_mulVec
-- name    : GlobalTheory.FrobStep.comb_mulVec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:03:10.691969+00:00
-- url     : https://prove2.me/theorems/a371f7c0-a5e7-52fe-93c6-e55b17288569
-- title:
--   Frob Step: comb mul Vec
-- statement:
--   The Frob Step construction uses the comb mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerSeriesFrobeniusTwistLinearCombinationModInt.lean#L44-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerSeriesFrobeniusTwistLinearCombinationModInt.lean#L44-L51

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_e7.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSeriesFrobeniusTwistLinearCombinationModInt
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
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.FrobStep
variable {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q]

theorem GlobalTheory.FrobStep.comb_mulVec {σ : Type} {ι : Type} [Fintype ι] (M : Matrix ι ι B) (v : ι → B)
    (e : ι → MvPowerSeries σ Q) :
    comb (M.mulVec v) e = ∑ i, algebraMap B Q (v i) • comb (fun l => M l i) e := by sorry
