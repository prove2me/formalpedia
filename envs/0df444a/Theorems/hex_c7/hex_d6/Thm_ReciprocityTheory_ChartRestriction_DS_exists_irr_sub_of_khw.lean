-- Prove2me | Theorems.hex_c7.hex_d6.Thm_ReciprocityTheory_ChartRestriction_DS_exists_irr_sub_of_khw
-- name    : ReciprocityTheory.ChartRestriction.DS.exists_irr_sub_of_khw
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T14:33:47.53053+00:00
-- url     : https://prove2.me/theorems/c7d697d0-46c1-5a59-99c5-96aee781e079
-- title:
--   DS: exists irr sub of khw
-- statement:
--   The DS construction uses the exists irr sub of khw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/VNormSqLowKSubRootLt.lean#L132-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/VNormSqLowKSubRootLt.lean#L132-L137

import Definitions.hex_d1.hex_96.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_BridgeKType
import Definitions.hex_5f.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_BridgeExpK
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_39.hex_ee.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFCoreA
import Definitions.hex_b1.hex_20.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_VogDrop
import Definitions.hex_e3.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_VNormSqLowKSubRootLt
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
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {ε : Fin n → Bool}
  {E : Fin n → Fin n → Module.End ℂ M}

theorem ReciprocityTheory.ChartRestriction.DS.exists_irr_sub_of_khw (hE : IsGlRep E) (hU : IsInfUnitary ε E) (S : Submodule ℂ M)
    (hSf : FiniteDimensional ℂ S) (hSk : IsKStableSub ε E S) {μ : Fin n → ℝ} {y : M} (hyS : y ∈ S) (hy0 : y ≠ 0)
    (hy : IsKHWVec ε E μ y) : ∃ S' : Submodule ℂ M, S' ≤ S ∧ y ∈ S' ∧ IsKIrrHW ε E μ S' := by sorry
