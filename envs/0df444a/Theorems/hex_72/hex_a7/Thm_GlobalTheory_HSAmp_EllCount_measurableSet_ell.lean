-- Prove2me | Theorems.hex_72.hex_a7.Thm_GlobalTheory_HSAmp_EllCount_measurableSet_ell
-- name    : GlobalTheory.HSAmp.EllCount.measurableSet_ell
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:09:37.806511+00:00
-- url     : https://prove2.me/theorems/72a7d00f-7a46-5abf-b045-c1cabaf5ef35
-- title:
--   Ell Count: measurable Set ell
-- statement:
--   The Ell Count construction uses the measurable Set ell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VolumeEqLintegral.lean#L118-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VolumeEqLintegral.lean#L118-L121

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_05.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeEqLintegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Filter Topology MeasureTheory GlobalTheory.HSAmp
open scoped ComplexOrder Matrix
open GlobalTheory GlobalTheory.HSAmp GlobalTheory.HSAmp.EllCount
variable {ι : Type} [Fintype ι]

theorem GlobalTheory.HSAmp.EllCount.measurableSet_ell (A : Matrix ι ι ℝ) (c : ℝ) : MeasurableSet {x : ι → ℝ | bf A x x ≤ c} := by sorry
