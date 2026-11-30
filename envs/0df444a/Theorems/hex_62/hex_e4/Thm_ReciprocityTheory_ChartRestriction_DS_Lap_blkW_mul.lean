-- Prove2me | Theorems.hex_62.hex_e4.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_blkW_mul
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.blkW_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:50:37.147117+00:00
-- url     : https://prove2.me/theorems/62e43e30-87f7-4e3e-9331-9d2bc99e05e8
-- title:
--   Lap: blk W mul
-- statement:
--   The Lap construction uses the blk W mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/SpectralGap/ContinuousBlkWConj.lean#L143-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/SpectralGap/ContinuousBlkWConj.lean#L143-L154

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

theorem ReciprocityTheory.ChartRestriction.DS.Lap.blkW_mul {k r : ℕ} (y₁ y₂ : Mat k r)
    (hrow : ∀ i : Fin (2 * r + k + 1), ¬(r ≤ i.val ∧ i.val < r + k) → ∀ j, y₂ i j = if i = j then 1 else 0) :
    blkW k r (y₁ * y₂) = blkW k r y₁ * blkW k r y₂ := by sorry
