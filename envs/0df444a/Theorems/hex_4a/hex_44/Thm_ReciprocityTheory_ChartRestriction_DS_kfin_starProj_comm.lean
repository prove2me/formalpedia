-- Prove2me | Theorems.hex_4a.hex_44.Thm_ReciprocityTheory_ChartRestriction_DS_kfin_starProj_comm
-- name    : ReciprocityTheory.ChartRestriction.DS.kfin_starProj_comm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:09:22.201328+00:00
-- url     : https://prove2.me/theorems/4a44da2e-9892-5459-b216-2cdc1411a371
-- title:
--   DS: kfin star Proj comm
-- statement:
--   The DS construction uses the kfin star Proj comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/PropsKfin.lean#L39-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/PropsKfin.lean#L39-L48

import Definitions.hex_4a.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ExistsKhwGenSubOfKType
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
import Definitions.hex_c4.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsKfin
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
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem ReciprocityTheory.ChartRestriction.DS.kfin_starProj_comm (U : H →L[ℂ] H) (hU : ∀ x, ‖U x‖ = ‖x‖) (S : Submodule ℂ H)
    [FiniteDimensional ℂ S] [S.HasOrthogonalProjection] (hS : ∀ x ∈ S, U x ∈ S) (w : H) :
    S.starProjection (U w) = U (S.starProjection w) := by sorry
