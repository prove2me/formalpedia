-- Prove2me | Theorems.hex_9c.hex_08.Thm_Formalism_MainNotions_Gaps_FamilyHypotheses_deepIn_iff
-- name    : Formalism.MainNotions.Gaps.FamilyHypotheses.deepIn_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:00:41.94338+00:00
-- url     : https://prove2.me/theorems/9c088a77-1e1b-5443-b475-c8f3c9b51b38
-- title:
--   Family Hypotheses: deep In iff
-- statement:
--   The Family Hypotheses construction uses the deep In iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/AdmissibleModuleIffLatticeQuotients.lean#L78-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/AdmissibleModuleIffLatticeQuotients.lean#L78-L80

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_2e.hex_75.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_GlobalFamilyData
import Definitions.hex_13.hex_1c.Def_Formalism_LocalToGlobal_LatticeGeometry_ViewsC
import Definitions.hex_2c.hex_03.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_OEOsInjective
import Definitions.hex_0a.hex_f6.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AdmissibleModuleIffLatticeQuotients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Geo NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.FamilyHypotheses
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}

theorem Formalism.MainNotions.Gaps.FamilyHypotheses.deepIn_iff (X : PJ D B P j) (ka : WeightFamilies.Wt D j) (large₂ : SizeData₂ D) (CG AG Pd : ℝ) :
    Formalism.MainNotions.Gaps.EtaleWeightGaps.DeepIn X ka large₂ CG AG Pd ↔ Formalism.MainNotions.Gaps.EtaleWeightGaps.DeepHerm X ka ∧ Formalism.MainNotions.Gaps.EtaleWeightGaps.DeepSubMul X ∧
      Formalism.MainNotions.Gaps.EtaleWeightGaps.DeepLogD X ka Pd ∧ Formalism.MainNotions.Gaps.EtaleWeightGaps.PageGd X ka large₂ CG AG Pd := by sorry
