-- Prove2me | Theorems.hex_c7.hex_d1.Thm_GlobalTheory_Cusp_Stages_integral_integral
-- name    : GlobalTheory.Cusp.Stages.integral_integral
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:23:53.688422+00:00
-- url     : https://prove2.me/theorems/c7d19cc2-b034-5d16-9d93-39d5ab03991a
-- title:
--   Stages: integral integral
-- statement:
--   The Stages construction uses the integral integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurePreservingConj.lean#L108-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurePreservingConj.lean#L108-L156

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_6b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurePreservingConj
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal Pointwise
noncomputable section
open GlobalTheory GlobalTheory.Cusp GlobalTheory.Cusp.Stages
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {Γ N N' : Subgroup G} [DiscreteTopology Γ] [LocallyCompactSpace N]
  [LocallyCompactSpace N']

theorem GlobalTheory.Cusp.Stages.integral_integral (hle : N' ≤ N) (hn : ∀ p ∈ N, ∀ n ∈ N', p * n * p⁻¹ ∈ N') (hc : Cocompact Γ N)
    (hc' : Cocompact Γ N') (μ : Measure N) [μ.IsHaarMeasure] (μ' : Measure N') [μ'.IsHaarMeasure]
    {φ : G → ℂ} (hφ : LeftInv Γ φ) (hφc : Continuous φ) (x : G) :
    ∫ n in stdDom (Γ.subgroupOf N), ∫ m in stdDom (Γ.subgroupOf N'), φ (m * (n * x)) ∂μ' ∂μ =
      μ'.real (stdDom (Γ.subgroupOf N'))⁻¹ • ∫ n in stdDom (Γ.subgroupOf N), φ (n * x) ∂μ := by sorry
