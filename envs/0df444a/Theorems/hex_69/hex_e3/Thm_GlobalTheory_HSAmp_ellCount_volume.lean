-- Prove2me | Theorems.hex_69.hex_e3.Thm_GlobalTheory_HSAmp_ellCount_volume
-- name    : GlobalTheory.HSAmp.ellCount_volume
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:20:26.21871+00:00
-- url     : https://prove2.me/theorems/69e3ced1-984f-5b6f-a3ac-83973f4a2237
-- title:
--   HSAmp: ell Count volume
-- statement:
--   The HSAmp construction uses the ell Count volume property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VolumeEqLintegral.lean#L129-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VolumeEqLintegral.lean#L129-L168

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
open GlobalTheory GlobalTheory.HSAmp
open EllCount

theorem GlobalTheory.HSAmp.ellCount_volume : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ), A.PosDef → ∀ s R : ℝ, 0 ≤ s → 0 ≤ R →
    (∀ x : ι → ℝ, ∃ z : ι → ℤ, ∑ i, ∑ j, A i j * (x i - z i) * (x j - z j) ≤ s ^ 2) →
    {z : ι → ℤ | ∑ i, ∑ j, A i j * (z i : ℝ) * (z j : ℝ) ≤ R ^ 2}.Finite ∧
    volume {x : ι → ℝ | ∑ i, ∑ j, A i j * x i * x j ≤ R ^ 2} ≤ (ellCount A (R + s) : ENNReal) ∧
    (ellCount A R : ENNReal) ≤ volume {x : ι → ℝ | ∑ i, ∑ j, A i j * x i * x j ≤ (R + s) ^ 2} := by sorry
