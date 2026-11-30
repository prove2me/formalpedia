-- Prove2me | Theorems.hex_99.hex_2a.Thm_GlobalTheory_T_haar_measure_closed_compact_decomp
-- name    : GlobalTheory.T.haar_measure_closed_compact_decomp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:36:22.832615+00:00
-- url     : https://prove2.me/theorems/992a5626-9ff8-41e5-878b-33aa995b1bac
-- title:
--   T: haar measure closed compact decomp
-- statement:
--   The T construction uses the haar measure closed compact decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarMeasureClosedCompactDecompStatement.lean#L6-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarMeasureClosedCompactDecompStatement.lean#L6-L11

import Mathlib
import Definitions.hex_8f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureClosedCompactDecomp
import Mathlib
import Definitions.hex_ec.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureClosedCompactDecompStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.haar_measure_closed_compact_decomp : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (Q K : Subgroup G), IsClosed (Q : Set G) → IsCompact (K : Set G) → (∀ g, ∃ q ∈ Q, ∃ k ∈ K, g = q * k) →
    ∀ (ν : Measure Q) (κ : Measure K) [ν.IsHaarMeasure] [κ.IsHaarMeasure], ∃ c : ENNReal, c ≠ 0 ∧ c ≠ ⊤ ∧
      ∀ φ : G → ENNReal, Measurable φ → ∫⁻ g, φ g ∂μ = c * ∫⁻ k, ∫⁻ q, φ (q.1 * k.1) ∂ν ∂κ := by sorry
