-- Prove2me | Theorems.hex_8a.hex_d6.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_sum_blk
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.sum_blk
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:02:54.613054+00:00
-- url     : https://prove2.me/theorems/8ad61666-7fb4-4198-891a-03a748f03c95
-- title:
--   Lap: sum blk
-- statement:
--   The Lap construction uses the sum blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/SpectralGap/ContinuousBlkWConj.lean#L50-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/SpectralGap/ContinuousBlkWConj.lean#L50-L68

import Definitions.hex_66.hex_46.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_BesselIntegralSquareIntegrable
import Definitions.hex_77.hex_ab.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_UHMulInv
import Definitions.hex_bf.hex_4e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MulVecFixOfSupp
import Definitions.hex_a9.hex_cf.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_ContinuousBlkWConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap

theorem ReciprocityTheory.ChartRestriction.DS.Lap.sum_blk {k r : ℕ} (f : Fin (2 * r + k + 1) → ℂ)
    (hf : ∀ l : Fin (2 * r + k + 1), ¬(r ≤ l.val ∧ l.val < r + k) → f l = 0) :
    ∑ l, f l = ∑ c : Fin k, f ⟨r + c.val, by omega⟩ := by sorry
