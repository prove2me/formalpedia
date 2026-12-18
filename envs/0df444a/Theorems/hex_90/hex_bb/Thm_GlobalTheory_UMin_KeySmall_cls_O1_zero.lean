-- Prove2me | Theorems.hex_90.hex_bb.Thm_GlobalTheory_UMin_KeySmall_cls_O1_zero
-- name    : GlobalTheory.UMin.KeySmall.cls_O1_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:57:47.644572+00:00
-- url     : https://prove2.me/theorems/90bb1012-815e-5ad2-875b-e88aaafc551d
-- title:
--   Key Small: cls O1 zero
-- statement:
--   The Key Small construction uses the cls O1 zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemRangeOfSmallTraits.lean#L354-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemRangeOfSmallTraits.lean#L354-L358

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCExtComplex
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SymTupOne
import Definitions.hex_7f.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyFormulaUnitOverNormalBaseOfFamilyUnitOfTraits
import Definitions.hex_e9.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdOfDvdInAllCompleteDVRNormalNoetherian
import Definitions.hex_98.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoOfCompatibleRationalLocalUnits
import Definitions.hex_ad.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KeyValuesDetOmegaDeltaUnitAffineOpensStatement
import Definitions.hex_3a.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyFamOne
import Definitions.hex_72.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UniformisationTriplesCompleteDVRTorsion
import Definitions.hex_20.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPointsOpenIntegralCover
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_fd.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteDvrSplitExt
import Definitions.hex_bc.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericPointMemModuliOfMeetsAbelianLocus
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_35.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRangeOfSmallTraits
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.KeyEven GlobalTheory.MBLow
open scoped CategoryTheory.Obj Cardinal
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UMin GlobalTheory.UMin.KeySmall

theorem GlobalTheory.UMin.KeySmall.cls_O1_zero (o : Type) [CommRing o] : CechPic.cls _ (ProjSpace.O1_isLB o 0) = 0 := by sorry
