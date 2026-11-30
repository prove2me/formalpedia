-- Prove2me | Theorems.hex_db.hex_4e.Thm_GlobalTheory_T_quotient_haar_measure_normal
-- name    : GlobalTheory.T.quotient_haar_measure_normal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:33:16.922835+00:00
-- url     : https://prove2.me/theorems/db4e0cd9-a61b-4082-948d-7a05e3ab3211
-- title:
--   T: quotient haar measure normal
-- statement:
--   The T construction uses the quotient haar measure normal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientHaarMeasureNormalStatement.lean#L6-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotientHaarMeasureNormalStatement.lean#L6-L14

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientHaarMeasureNormal
import Mathlib
import Definitions.hex_05.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientHaarMeasureNormalStatement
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

theorem GlobalTheory.T.quotient_haar_measure_normal : ∀ (G M : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [LocallyCompactSpace M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] (Q N : Subgroup G),
    IsClosed (Q : Set G) → IsClosed (N : Set G) → N ≤ Q → (∀ q ∈ Q, ∀ u ∈ N, q * u * q⁻¹ ∈ N) → ∀ m : M →* G, Continuous m →
    (∀ x, m x ∈ Q) → (∀ q ∈ Q, ∃! z : N × M, q = z.1.1 * m z.2) → ∀ (μN : Measure N) (μM : Measure M) [μN.IsHaarMeasure]
    [μM.IsHaarMeasure] (d : M → ENNReal), Continuous d → (∀ x y, d (x * y) = d x * d y) → (∀ x, d x ≠ 0 ∧ d x ≠ ⊤) →
    (∀ x (f : G → ENNReal), Measurable f → ∫⁻ u, f (m x * u.1 * (m x)⁻¹) ∂μN = d x * ∫⁻ u, f u.1 ∂μN) →
    ∃ ν : Measure Q, ν.IsHaarMeasure ∧ ∀ φ : G → ENNReal, Measurable φ → ∫⁻ q, φ q.1 ∂ν = ∫⁻ x, ∫⁻ u, φ (u.1 * m x) * d x ∂μN ∂μM := by sorry
