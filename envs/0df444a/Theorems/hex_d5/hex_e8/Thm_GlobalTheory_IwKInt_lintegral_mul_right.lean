-- Prove2me | Theorems.hex_d5.hex_e8.Thm_GlobalTheory_IwKInt_lintegral_mul_right
-- name    : GlobalTheory.IwKInt.lintegral_mul_right
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:14:06.012677+00:00
-- url     : https://prove2.me/theorems/d5e82805-9726-4d72-a521-55077b0bd135
-- title:
--   Iw KInt: lintegral mul right
-- statement:
--   The Iw KInt construction uses the lintegral mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralMulRight.lean#L88-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralMulRight.lean#L88-L92

import Mathlib
import Definitions.hex_8f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureClosedCompactDecomp
import Definitions.hex_64.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralMulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IwKInt
open MeasureTheory MeasureTheory.Measure Topology Filter
open scoped NNReal ENNReal Pointwise
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
omit [T2Space G]

theorem GlobalTheory.IwKInt.lintegral_mul_right (ν : Measure G) [ν.IsHaarMeasure] {ψ : G → ℝ≥0∞} (hψ : Measurable ψ) (q : G) :
    ∫⁻ x, ψ (x * q) ∂ν = modularCharacterFun q * ∫⁻ x, ψ x ∂ν := by sorry
