-- Prove2me | Theorems.hex_b3.hex_2c.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_inv_mem_UH__b57cdb61b494
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Lap_inv_mem_UH__b57cdb61b494
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:23:32.646908+00:00
-- url     : https://prove2.me/theorems/b32cdc6f-ef0b-496c-8d51-a187cced532b
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Lap inv mem UH  b57cdb61b494: P2 M Reciprocity Theory Chart Restriction DS Lap inv mem UH  b57cdb61b494
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Lap inv mem UH  b57cdb61b494 construction uses the P2 M Reciprocity Theory Chart Restriction DS Lap inv mem UH  b57cdb61b494 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/SpectralGap/ContinuousBlkWConj.lean#L22-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/SpectralGap/ContinuousBlkWConj.lean#L22-L30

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

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Lap_inv_mem_UH__b57cdb61b494 {k r : ℕ} {g : Mat k r} (hg : g ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r)) :
    g⁻¹ ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Lap».«inv_mem_UH'» := P2M_ReciprocityTheory_ChartRestriction_DS_Lap_inv_mem_UH__b57cdb61b494
