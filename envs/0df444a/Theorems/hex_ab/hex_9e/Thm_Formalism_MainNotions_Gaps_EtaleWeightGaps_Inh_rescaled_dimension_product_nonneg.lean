-- Prove2me | Theorems.hex_ab.hex_9e.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_rescaled_dimension_product_nonneg
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh.rescaled_dimension_product_nonneg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:45:54.766479+00:00
-- url     : https://prove2.me/theorems/ab9e0cb7-0465-541d-8848-37529d64115b
-- title:
--   Inh: rescaled dimension product nonneg
-- statement:
--   The Inh construction uses the rescaled dimension product nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/SubsingletonQuotientOfIdealEqTop.lean#L743-L748
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/SubsingletonQuotientOfIdealEqTop.lean#L743-L748

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightAlgebra
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Definitions.hex_ab.hex_0b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SubsingletonQuotientOfIdealEqTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D}

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh.rescaled_dimension_product_nonneg (large₂ : SizeData₂ D) {j : ℕ} (wL : WeightFamilies.Wt D j) :
    0 ≤ PI4 D j (1009 * Zb D large₂) (81 * Zb D large₂ ^ 2) * WeightFamilies.dimY D j * wL.size := by sorry
