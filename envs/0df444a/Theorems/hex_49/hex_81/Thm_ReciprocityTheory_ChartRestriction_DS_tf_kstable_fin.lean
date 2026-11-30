-- Prove2me | Theorems.hex_49.hex_81.Thm_ReciprocityTheory_ChartRestriction_DS_tf_kstable_fin
-- name    : ReciprocityTheory.ChartRestriction.DS.tf_kstable_fin
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T17:00:01.875766+00:00
-- url     : https://prove2.me/theorems/4981fb12-a87c-53be-b548-ef5c57a11695
-- title:
--   DS: tf kstable fin
-- statement:
--   The DS construction uses the tf kstable fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/TraceFormulaL.lean#L17-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/TraceFormulaL.lean#L17-L36

import Definitions.hex_d7.hex_9f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaI
import Definitions.hex_a2.hex_70.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaJ
import Definitions.hex_e7.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaK
import Definitions.hex_ec.hex_2e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsEquiv
import Definitions.hex_c4.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsKfin
import Definitions.hex_47.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdegTransfer
import Definitions.hex_cb.hex_8d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}

theorem ReciprocityTheory.ChartRestriction.DS.tf_kstable_fin (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E) {V0 : Submodule ℂ D}
    (hVf : FiniteDimensional ℂ V0) (hVK : IsKStableSub ε E V0) {k : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ Kset ε)
    {v : D} (hv : v ∈ V0) : σ k (v : H) ∈ V0.map D.subtype := by sorry
