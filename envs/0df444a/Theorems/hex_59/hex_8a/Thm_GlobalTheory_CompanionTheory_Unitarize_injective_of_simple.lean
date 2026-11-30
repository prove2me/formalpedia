-- Prove2me | Theorems.hex_59.hex_8a.Thm_GlobalTheory_CompanionTheory_Unitarize_injective_of_simple
-- name    : GlobalTheory.CompanionTheory.Unitarize.injective_of_simple
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T14:29:18.454154+00:00
-- url     : https://prove2.me/theorems/598ac1be-6602-53fc-bc78-362500f1d7a0
-- title:
--   Unitarize: injective of simple
-- statement:
--   The Unitarize construction uses the injective of simple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsUnitaryImage.lean#L15-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsUnitaryImage.lean#L15-L26

import Mathlib
import Definitions.hex_5f.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Smooth
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_ab.hex_6e.Def_Formalism_RealPlaceAnalysis_StatementA
import Definitions.hex_52.hex_ea.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsUnitaryImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ChartRestriction.DS
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Unitarize
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {X : Type*} [AddCommGroup X] [Module ℂ X]

theorem GlobalTheory.CompanionTheory.Unitarize.injective_of_simple {M : Type*} [AddCommGroup M] [Module ℂ M]
    {E : Fin n → Fin n → Module.End ℂ X} {F : Fin n → Fin n → Module.End ℂ M}
    (hS : ∀ W : Submodule ℂ X, (∀ a b, ∀ x ∈ W, E a b x ∈ W) → W = ⊥ ∨ W = ⊤)
    (c : X →ₗ[ℂ] M) (hc : ∀ a b x, c (E a b x) = F a b (c x)) (h0 : c ≠ 0) :
    Function.Injective c := by sorry
