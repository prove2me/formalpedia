-- Prove2me | Theorems.hex_b7.hex_0b.Thm_GroundTheory_Automorphic_RestrictedHaar_lintegral_fin_nat_prod_eq_prod
-- name    : GroundTheory.Automorphic.RestrictedHaar.lintegral_fin_nat_prod_eq_prod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:43:32.552441+00:00
-- url     : https://prove2.me/theorems/b70b633c-744b-5fdd-90f2-2671959a9763
-- title:
--   Restricted Haar: lintegral fin nat prod eq prod
-- statement:
--   The Restricted Haar construction uses the lintegral fin nat prod eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RestrictedHaarProduct.lean#L15-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RestrictedHaarProduct.lean#L15-L35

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
set_option backward.isDefEq.respectTransparency false

theorem GroundTheory.Automorphic.RestrictedHaar.lintegral_fin_nat_prod_eq_prod {n : ℕ} {E : Fin n → Type*} {mE : ∀ i, MeasurableSpace (E i)}
    {μ : (i : Fin n) → Measure (E i)} [∀ i, SigmaFinite (μ i)] (f : (i : Fin n) → E i → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : (i : Fin n) → E i, ∏ i, f i (x i) ∂(Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂(μ i) := by sorry
