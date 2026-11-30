-- Prove2me | Theorems.hex_74.hex_9c.Thm_ReciprocityTheory_ChartRestriction_DS_isKTypeOf_of_isKIrrHW
-- name    : ReciprocityTheory.ChartRestriction.DS.isKTypeOf_of_isKIrrHW
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T14:32:32.205758+00:00
-- url     : https://prove2.me/theorems/749c8340-3f10-5572-b7a4-d6218baf2f21
-- title:
--   DS: is KType Of of is KIrr HW
-- statement:
--   The DS construction uses the is KType Of of is KIrr HW property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/BridgeKType.lean#L264-L374
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/BridgeKType.lean#L264-L374

import Definitions.hex_94.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Bridge
import Definitions.hex_c7.hex_64.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_BridgeWt
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_d1.hex_96.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_BridgeKType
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
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}

theorem ReciprocityTheory.ChartRestriction.DS.isKTypeOf_of_isKIrrHW (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E) {Λ : Fin n → ℝ}
    {V : Submodule ℂ D} (hV : IsKIrrHW ε E Λ V)
    (hVK : ∀ k ∈ Kset ε, ∀ v ∈ V, ∃ w ∈ V, (w : H) = σ k v)
    (hwt : ∀ (μ : Fin n → ℝ) (x : D), x ∈ V → x ≠ 0 → (∀ a, E a a x = ((μ a : ℝ) : ℂ) • x) →
      Formalism.MainNotions.S.CDom ε μ Λ) :
    Formalism.MainNotions.S.IsKTypeOf ε σ Λ (V.map D.subtype) := by sorry
