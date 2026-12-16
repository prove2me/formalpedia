-- Prove2me | Theorems.hex_73.hex_8a.Thm_GlobalTheory_GradedNorm_mix_comparable_of_le
-- name    : GlobalTheory.GradedNorm.mix_comparable_of_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:24:48.972578+00:00
-- url     : https://prove2.me/theorems/738a9cf1-0816-5593-931b-d0cfed632f95
-- title:
--   Graded Norm: mix comparable of le
-- statement:
--   The Graded Norm construction uses the mix comparable of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedFormComparisonPosSemidef.lean#L15-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedFormComparisonPosSemidef.lean#L15-L43

import Mathlib
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_96.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComparableHermitianFormsDetBounds
import Definitions.hex_b7.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvexCombinationMetricSandwich
import Definitions.hex_d4.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedFormComparisonPosSemidef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GradedNorm
open Matrix GlobalTheory.LieMet

theorem GlobalTheory.GradedNorm.mix_comparable_of_le {n : ℕ} {B B₀ : Matrix (Fin n) (Fin n) ℂ} {s r R κ C : ℝ} (hB : B.PosDef)
    (hB₀ : B₀.PosDef) (hr : 1 ≤ r) (hrR : r ≤ Real.sqrt R) (hR : 2 ≤ R) (hC : 0 ≤ C) (hκ : 2 * C + 2 < κ)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hs' : 1 - s ≤ (r / R) ^ κ) (hle : (((r ^ C : ℝ) : ℂ) • B - B₀).PosSemidef) :
    ((((1 - R⁻¹)⁻¹ : ℝ) : ℂ) • B - mix s B₀ B).PosSemidef ∧
      ((((1 - R⁻¹)⁻¹ : ℝ) : ℂ) • mix s B₀ B - B).PosSemidef := by sorry
