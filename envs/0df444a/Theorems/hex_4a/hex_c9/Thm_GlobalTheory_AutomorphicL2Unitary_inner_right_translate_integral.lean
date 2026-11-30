-- Prove2me | Theorems.hex_4a.hex_c9.Thm_GlobalTheory_AutomorphicL2Unitary_inner_right_translate_integral
-- name    : GlobalTheory.AutomorphicL2Unitary.inner_right_translate_integral
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:28:13.469767+00:00
-- url     : https://prove2.me/theorems/4ac93953-e974-5b98-a6d2-7921b201a5da
-- title:
--   Automorphic L2 Unitary: inner right translate integral
-- statement:
--   The Automorphic L2 Unitary construction uses the inner right translate integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InnerRightRegularRepSubEqIntervalIntegralDerivat.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InnerRightRegularRepSubEqIntervalIntegralDerivat.lean#L19-L24

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_f6.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InnerRightRegularRepSubEqIntervalIntegralDerivat
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.AutomorphicL2Unitary
open GlobalTheory GlobalTheory.AutomorphicL2Unitary
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {Γ : Subgroup G} [DiscreteTopology Γ] {μ : Measure G}
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

theorem GlobalTheory.AutomorphicL2Unitary.inner_right_translate_integral {φ : G → ℂ} (h : MemL2Quotient Γ μ φ) (g : G) (H : L2 Γ μ) :
    inner ℂ H (R Γ μ g h.toL2) = ∫ q, starRingEnd ℂ (H q) * φ (sec Γ q * g) ∂quotMeasure Γ μ := by sorry
