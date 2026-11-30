-- Prove2me | Theorems.hex_65.hex_82.Thm_GlobalTheory_IwKInt_exists_height
-- name    : GlobalTheory.IwKInt.exists_height
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:40:44.476226+00:00
-- url     : https://prove2.me/theorems/65829c73-35e6-4dbd-8112-04f1b387fd20
-- title:
--   Iw KInt: exists height
-- statement:
--   The Iw KInt construction uses the exists height property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralMulRight.lean#L37-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralMulRight.lean#L37-L82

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
omit [LocallyCompactSpace G]

theorem GlobalTheory.IwKInt.exists_height {Q K : Subgroup G} (hQ : IsClosed (Q : Set G)) (hK : IsCompact (K : Set G))
    (hQK : ∀ g, ∃ q ∈ Q, ∃ k ∈ K, g = q * k) (χ : Q →* ℝ≥0) (hχ : Continuous χ) :
    ∃ h : G → ℝ≥0, Continuous h ∧ (∀ x, h x ≠ 0) ∧ (∀ q : Q, ∀ x, h (q * x) = χ q * h x) ∧
      ∀ x, ∀ k ∈ K, h (x * k) = h x := by sorry
