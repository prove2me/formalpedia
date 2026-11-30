-- Prove2me | Theorems.hex_63.hex_dd.Thm_GlobalTheory_T_lattice_count_integrable_bound
-- name    : GlobalTheory.T.lattice_count_integrable_bound
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:29:42.125018+00:00
-- url     : https://prove2.me/theorems/63dd2edb-313c-591d-879b-aa3c4ef2b627
-- title:
--   T: lattice count integrable bound
-- statement:
--   The T construction uses the lattice count integrable bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeCountIntegrableBoundStatement.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeCountIntegrableBoundStatement.lean#L7-L10

import Mathlib
import Definitions.hex_66.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCountIntegrableBound
import Mathlib
import Definitions.hex_5a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCountIntegrableBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lattice_count_integrable_bound : ∀ (G : Type) [Group G] [MeasurableSpace G] [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant] (φ h : G → ℝ≥0∞), Measurable φ →
    ∫⁻ g, φ g ∂μ ≠ ⊤ → ∀ (T : ℕ → Finset G) (c : ℕ) (t : ℝ), (∀ m, 0 < m → (T m).card ≤ m ^ c) → (c : ℝ) + 1 < t →
    (∀ g, ∃ m, 0 < m ∧ ∃ x ∈ T m, h g ≤ (m : ℝ≥0∞) ^ (-t) * φ (x⁻¹ * g)) → ∫⁻ g, h g ∂μ ≠ ⊤ := by sorry
