-- Prove2me | Theorems.hex_96.hex_79.Thm_GlobalTheory_MomDisc_exists_reps
-- name    : GlobalTheory.MomDisc.exists_reps
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T21:48:54.926109+00:00
-- url     : https://prove2.me/theorems/96799527-4bef-5d0f-9a40-c43ffc212336
-- title:
--   Mom Disc: exists reps
-- statement:
--   The Mom Disc construction uses the exists reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormDiscriminantSuperlatticeOddIndexEq.lean#L39-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormDiscriminantSuperlatticeOddIndexEq.lean#L39-L112

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulPowTwoLeTripleProdOfGe
import Definitions.hex_a3.hex_da.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeierstrassPSuperlatticeHalfPeriodProdStatement
import Definitions.hex_c1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormDiscriminantSuperlatticeOddIndexEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne GlobalTheory.MomN PowerSeries
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.MomDisc

theorem GlobalTheory.MomDisc.exists_reps (L L' : PeriodPair) (N : ℕ) (hN0 : N ≠ 0) (hLL : L.lattice ≤ L'.lattice)
    (hN : ∀ x ∈ L'.lattice, (N : ℂ) * x ∈ L.lattice) :
    ∃ T : Finset ℂ, (∀ t ∈ T, t ∈ L'.lattice ∧ t ∉ L.lattice) ∧
      (∀ t ∈ T, ∀ t' ∈ T, t - t' ∈ L.lattice → t = t') ∧
      ∀ x ∈ L'.lattice, x ∈ L.lattice ∨ ∃ t ∈ T, x - t ∈ L.lattice := by sorry
