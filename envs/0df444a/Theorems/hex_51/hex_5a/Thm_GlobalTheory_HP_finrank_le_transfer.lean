-- Prove2me | Theorems.hex_51.hex_5a.Thm_GlobalTheory_HP_finrank_le_transfer
-- name    : GlobalTheory.HP.finrank_le_transfer
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:32:41.659353+00:00
-- url     : https://prove2.me/theorems/515ab4a4-1fe1-5783-828e-c695c6237463
-- title:
--   HP: finrank le transfer
-- statement:
--   The HP construction uses the finrank le transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/BlockRowSubstitutionPreservesComplexSpan.lean#L329-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/BlockRowSubstitutionPreservesComplexSpan.lean#L329-L357

import Mathlib
import Definitions.hex_e6.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypCard
import Definitions.hex_60.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_CompInjLocJ
import Definitions.hex_46.hex_3c.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOfRatInv
import Definitions.hex_06.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_LowestInvariantLeDelta
import Definitions.hex_b3.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ProdMemSpan
import Definitions.hex_5a.hex_18.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LBidetLemmas
import Definitions.hex_42.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_UnramifiedQuadraticSetting
import Definitions.hex_cb.hex_33.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CastGLSymmBc
import Definitions.hex_cd.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NatActRVtupR
import Definitions.hex_eb.hex_ed.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationClassTranslateMem
import Definitions.hex_ed.hex_02.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SwRowGenMonomial
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_8b.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylLatticeDescentHolds
import Definitions.hex_44.hex_1d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_LiMap
import Definitions.hex_3d.hex_92.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_PStabEq
import Definitions.hex_b7.hex_51.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypVin
import Definitions.hex_1c.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_LocCore
import Definitions.hex_1f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypTwA
import Definitions.hex_c6.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ExistsIsCGBases
import Definitions.hex_49.hex_42.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypLat
import Definitions.hex_c0.hex_16.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypChi
import Definitions.hex_56.hex_fd.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_TiedCls
import Definitions.hex_e7.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_LocTiesOf
import Definitions.hex_3c.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan
import Definitions.hex_75.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ClsChartedLabAt
import Definitions.hex_d3.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockRowSubstitutionPreservesComplexSpan
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HP
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms NumberField Module Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PCard
  GlobalTheory.HP
variable {LL K C Y WK V : Type} [Field LL] [Field K] [Field C] (e : LL →+* K)
  [AddCommGroup Y] [Module LL Y] [AddCommGroup WK] [Module K WK] [AddCommGroup V] [Module C V]

theorem GlobalTheory.HP.finrank_le_transfer (φK : Y →+ WK) (hK : ∀ (a : LL) y, φK (a • y) = e a • φK y)
    (φC : Y →+ V) [FiniteDimensional C V]
    (hind : ∀ (k : ℕ) (y : Fin k → Y), LinearIndependent LL y → LinearIndependent C (φC ∘ y))
    (N : Submodule K WK) (hN : N ≤ Submodule.span K (Set.range φK)) :
    FiniteDimensional K N ∧ finrank K N ≤ finrank C V := by sorry
