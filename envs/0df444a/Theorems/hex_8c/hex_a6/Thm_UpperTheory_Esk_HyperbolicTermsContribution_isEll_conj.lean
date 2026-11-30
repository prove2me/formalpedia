-- Prove2me | Theorems.hex_8c.hex_a6.Thm_UpperTheory_Esk_HyperbolicTermsContribution_isEll_conj
-- name    : UpperTheory.Esk.HyperbolicTermsContribution.isEll_conj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:11:43.664562+00:00
-- url     : https://prove2.me/theorems/8ca63003-1969-41ab-8126-972b612dd423
-- title:
--   Hyperbolic Terms Contribution: is Ell conj
-- statement:
--   The Hyperbolic Terms Contribution construction uses the is Ell conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfFhyp.lean#L18-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfFhyp.lean#L18-L40

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_4b.hex_a1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_PfFhyp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HyperbolicTermsContribution
open UpperTheory.Esk

theorem UpperTheory.Esk.HyperbolicTermsContribution.isEll_conj {F : Type} [Field F]
    (hfix : ∀ (s : Fin 2 → F) (γ δ : GL (Fin 2) F), Fix s ((δ : PG F) * γ * (δ : PG F)⁻¹) ↔
      ∃ c : F, (s ᵥ* δ.val) ᵥ* γ.val = c • (s ᵥ* δ.val)) (g γ : PG F) :
    IsEll (g * γ * g⁻¹) ↔ IsEll γ := by sorry
