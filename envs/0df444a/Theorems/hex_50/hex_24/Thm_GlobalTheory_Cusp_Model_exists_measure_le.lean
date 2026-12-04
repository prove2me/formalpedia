-- Prove2me | Theorems.hex_50.hex_24.Thm_GlobalTheory_Cusp_Model_exists_measure_le
-- name    : GlobalTheory.Cusp.Model.exists_measure_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:25:19.354484+00:00
-- url     : https://prove2.me/theorems/50242469-9af6-546b-ac26-03583c5e4e78
-- title:
--   Model: exists measure le
-- statement:
--   The Model construction uses the exists measure le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ConstantOneNotCuspidalOfIsotropic.lean#L36-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ConstantOneNotCuspidalOfIsotropic.lean#L36-L64

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_aa.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstantOneNotCuspidalOfIsotropic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal Pointwise
open GlobalTheory GlobalTheory.Cusp GlobalTheory.Cusp.Model
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] {Γ N : Subgroup G} [DiscreteTopology Γ] {μ : Measure G}

theorem GlobalTheory.Cusp.Model.exists_measure_le [LocallyCompactSpace N] [μ.IsMulLeftInvariant] [SFinite μ] (hc : Cocompact Γ N) {U : Set G}
    (hU : IsCompact U) : ∃ m : ℕ, ∀ ψ : G → ℂ, LeftInv Γ ψ → Continuous ψ → (∀ x, constTermOn Γ N ψ x = 1) →
      μ U ≤ m * ∫⁻ q, ‖descend Γ ψ q‖ₑ ∂quotMeasure Γ μ := by sorry
