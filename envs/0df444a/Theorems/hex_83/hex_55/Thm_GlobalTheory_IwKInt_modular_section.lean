-- Prove2me | Theorems.hex_83.hex_55.Thm_GlobalTheory_IwKInt_modular_section
-- name    : GlobalTheory.IwKInt.modular_section
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:02:16.189818+00:00
-- url     : https://prove2.me/theorems/83555459-4b5a-549b-9ac6-4cd5d77f90ee
-- title:
--   Iw KInt: modular section
-- statement:
--   The Iw KInt construction uses the modular section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralMulRight.lean#L241-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralMulRight.lean#L241-L270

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

theorem GlobalTheory.IwKInt.modular_section {M : Type} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [MeasurableSpace M] [BorelSpace M]
    {Q N : Subgroup G} (hQ : IsClosed (Q : Set G)) [LocallyCompactSpace Q] (m : M →* G) (hm : ∀ x, m x ∈ Q)
    (μN : Measure N) (μM : Measure M) [μM.IsMulRightInvariant] (d : M → ℝ≥0∞) (hd : ∀ x y, d (x * y) = d x * d y)
    (hdT : ∀ x, d x ≠ ⊤) (ν : Measure Q) [ν.IsHaarMeasure]
    (hν : ∀ φ : G → ℝ≥0∞, Measurable φ → ∫⁻ q, φ q.1 ∂ν = ∫⁻ x, ∫⁻ u, φ (u.1 * m x) * d x ∂μN ∂μM) (y : M) :
    (modularCharacterFun (⟨m y, hm y⟩ : Q) : ℝ≥0∞) * d y = 1 := by sorry
