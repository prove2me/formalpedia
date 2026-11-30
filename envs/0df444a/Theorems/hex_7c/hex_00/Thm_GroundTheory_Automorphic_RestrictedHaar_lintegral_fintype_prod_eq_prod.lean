-- Prove2me | Theorems.hex_7c.hex_00.Thm_GroundTheory_Automorphic_RestrictedHaar_lintegral_fintype_prod_eq_prod
-- name    : GroundTheory.Automorphic.RestrictedHaar.lintegral_fintype_prod_eq_prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:45:25.238845+00:00
-- url     : https://prove2.me/theorems/7c00a13e-5a3d-4521-81f7-62460f140acd
-- title:
--   Restricted Haar: lintegral fintype prod eq prod
-- statement:
--   The Restricted Haar construction uses the lintegral fintype prod eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RestrictedHaarProduct.lean#L37-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RestrictedHaarProduct.lean#L37-L44

import Mathlib
import Definitions.hex_b7.hex_54.Def_GroundTheory_AutomorphicForms_RestrictedHaarProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology
open scoped ENNReal RestrictedProduct
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RestrictedHaar
set_option linter.unusedSectionVars false

theorem GroundTheory.Automorphic.RestrictedHaar.lintegral_fintype_prod_eq_prod {κ : Type*} [Fintype κ] {E : κ → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} {μ : (i : κ) → Measure (E i)} [∀ i, SigmaFinite (μ i)]
    (f : (i : κ) → E i → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : (i : κ) → E i, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂(μ i) := by sorry
