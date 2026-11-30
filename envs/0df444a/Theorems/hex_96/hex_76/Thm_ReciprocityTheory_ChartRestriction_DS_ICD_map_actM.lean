-- Prove2me | Theorems.hex_96.hex_76.Thm_ReciprocityTheory_ChartRestriction_DS_ICD_map_actM
-- name    : ReciprocityTheory.ChartRestriction.DS.ICD.map_actM
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:24:13.025435+00:00
-- url     : https://prove2.me/theorems/9676c93d-2b4a-5868-af53-4fbe0ded7604
-- title:
--   ICD: map act M
-- statement:
--   The ICD construction uses the map act M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/InfCharDataA.lean#L85-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/InfCharDataA.lean#L85-L94

import Definitions.hex_4a.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ExistsKhwGenSubOfKType
import Definitions.hex_f0.hex_a6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsLowK
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_ff.hex_4d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfCharDataA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
open ReciprocityTheory.ChartRestriction.DS.ICD
variable {ε : Fin n → Bool}
  {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  {σ₁ : Matrix (Fin n) (Fin n) ℂ → (H₁ →L[ℂ] H₁)} {D₁ : Submodule ℂ H₁} {E₁ : Fin n → Fin n → Module.End ℂ D₁}
  {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  {σ₂ : Matrix (Fin n) (Fin n) ℂ → (H₂ →L[ℂ] H₂)} {D₂ : Submodule ℂ H₂} {E₂ : Fin n → Fin n → Module.End ℂ D₂}

theorem ReciprocityTheory.ChartRestriction.DS.ICD.map_actM (hD₁ : IsDerivedOn ε σ₁ D₁ E₁) (hD₂ : IsDerivedOn ε σ₂ D₂ E₂) (Φ : H₁ →L[ℂ] H₂)
    (C₁ : Submodule ℂ H₁) (hint : ∀ g ∈ UJset ε, ∀ x ∈ C₁, Φ (σ₁ g x) = σ₂ g (Φ x))
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X) (x : D₁) (hx : (x : H₁) ∈ C₁) (y : D₂)
    (hxy : Φ (x : H₁) = (y : H₂)) :
    Φ ((actM E₁ X x : D₁) : H₁) = ((actM E₂ X y : D₂) : H₂) := by sorry
