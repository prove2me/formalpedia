-- Prove2me | Theorems.hex_b6.hex_8c.Thm_GlobalTheory_HSAmp_Count_abs_intCast_le_iff
-- name    : GlobalTheory.HSAmp.Count.abs_intCast_le_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:08:41.759188+00:00
-- url     : https://prove2.me/theorems/b68c0e9c-2987-536d-9378-be57bf6c36ee
-- title:
--   Count: abs int Cast le iff
-- statement:
--   The Count construction uses the abs int Cast le iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardBoundedHomogeneousIntFormFamilies.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardBoundedHomogeneousIntFormFamilies.lean#L8-L10

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_1f.hex_82.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MonomialCountAndBinomialEstimates
import Definitions.hex_93.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardBoundedHomogeneousIntFormFamilies
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MvPolynomial GlobalTheory.HSAmp
open GlobalTheory GlobalTheory.HSAmp GlobalTheory.HSAmp.Count

theorem GlobalTheory.HSAmp.Count.abs_intCast_le_iff (c : ℤ) {R : ℝ} (hR : 0 ≤ R) :
    |(c : ℝ)| ≤ R ↔ c ∈ Finset.Icc (-(⌊R⌋₊ : ℤ)) (⌊R⌋₊ : ℤ) := by sorry
