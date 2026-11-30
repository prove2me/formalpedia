-- Prove2me | Theorems.hex_99.hex_33.Thm_GlobalTheory_AutomorphicL2KernelIntegral_integrable_descend_orbitSum
-- name    : GlobalTheory.AutomorphicL2KernelIntegral.integrable_descend_orbitSum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:06:43.77612+00:00
-- url     : https://prove2.me/theorems/9933ea7d-c075-527a-a110-842b8d7ada7c
-- title:
--   Automorphic L2 Kernel Integral: integrable descend orbit Sum
-- statement:
--   The Automorphic L2 Kernel Integral construction uses the integrable descend orbit Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegrableDescendOrbitSum.lean#L9-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegrableDescendOrbitSum.lean#L9-L20

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_d7.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemLpLiftL2DiscreteQuotientOnCompactStatement
import Definitions.hex_3e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegrableDescendOrbitSum
import Theorems.hex_20.hex_9f.Thm_Formalism_ThetaLiftIndependence_orbitSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.AutomorphicL2Unitary
open GlobalTheory GlobalTheory.AutomorphicL2KernelIntegral

theorem GlobalTheory.AutomorphicL2KernelIntegral.integrable_descend_orbitSum {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Γ : Subgroup G} [DiscreteTopology Γ]
    {μ : Measure G} [μ.IsMulLeftInvariant] {h : G → ℂ} (hh : Integrable h μ) :
    Integrable (descend Γ (orbitSum Γ h)) (quotMeasure Γ μ) := by sorry
