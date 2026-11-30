-- Prove2me | Theorems.hex_ca.hex_d1.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_mulVec_fix_of_supp
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.mulVec_fix_of_supp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:43:08.307995+00:00
-- url     : https://prove2.me/theorems/cad12ac7-b8a3-5be3-874c-1b0d1e3c3ee9
-- title:
--   Lap: mul Vec fix of supp
-- statement:
--   The Lap construction uses the mul Vec fix of supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/SpectralGap/ContinuousBlkWConj.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/SpectralGap/ContinuousBlkWConj.lean#L46-L48

import Definitions.hex_66.hex_46.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_BesselIntegralSquareIntegrable
import Definitions.hex_77.hex_ab.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_UHMulInv
import Definitions.hex_bf.hex_4e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MulVecFixOfSupp
import Definitions.hex_a9.hex_cf.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_ContinuousBlkWConj
import Theorems.hex_0b.hex_52.Thm_UpperTheory_Reformulated_B_Qi20_mulVec_fix_of_supp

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

theorem ReciprocityTheory.ChartRestriction.DS.Lap.mulVec_fix_of_supp {m : ℕ} (y : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → ℂ)
    (h : ∀ j, v j ≠ 0 → ∀ i, y i j = if i = j then 1 else 0) : y *ᵥ v = v := by sorry
