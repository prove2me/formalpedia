-- Prove2me | Theorems.hex_bd.hex_18.Thm_ReciprocityTheory_ChartRestriction_DS_ICD_ktype_map
-- name    : ReciprocityTheory.ChartRestriction.DS.ICD.ktype_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:23:59.143943+00:00
-- url     : https://prove2.me/theorems/bd181e58-b280-58ee-9ace-195f3ed755a3
-- title:
--   ICD: ktype map
-- statement:
--   The ICD construction uses the ktype map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/InfCharDataA.lean#L120-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/InfCharDataA.lean#L120-L159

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
  {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] {σ₁ : Matrix (Fin n) (Fin n) ℂ → (H₁ →L[ℂ] H₁)}
  {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] {σ₂ : Matrix (Fin n) (Fin n) ℂ → (H₂ →L[ℂ] H₂)}

theorem ReciprocityTheory.ChartRestriction.DS.ICD.ktype_map (C₁ : Submodule ℂ H₁) (Φ : H₁ →ₗ[ℂ] H₂)
    (hinj : ∀ x ∈ C₁, ∀ y ∈ C₁, Φ x = Φ y → x = y)
    (hint : ∀ g ∈ Kset ε, ∀ x ∈ C₁, Φ (σ₁ g x) = σ₂ g (Φ x))
    (hst : ∀ g ∈ Kset ε, ∀ x ∈ C₁, σ₁ g x ∈ C₁)
    {Λ : Fin n → ℝ} {S : Submodule ℂ H₁} (hS : S ≤ C₁) (h : Formalism.MainNotions.S.IsKTypeOf ε σ₁ Λ S) :
    Formalism.MainNotions.S.IsKTypeOf ε σ₂ Λ (S.map Φ) := by sorry
