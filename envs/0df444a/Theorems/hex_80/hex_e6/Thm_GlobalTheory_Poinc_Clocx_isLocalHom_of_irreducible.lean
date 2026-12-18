-- Prove2me | Theorems.hex_80.hex_e6.Thm_GlobalTheory_Poinc_Clocx_isLocalHom_of_irreducible
-- name    : GlobalTheory.Poinc.Clocx.isLocalHom_of_irreducible
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T03:09:57.376173+00:00
-- url     : https://prove2.me/theorems/80e62ca8-d257-52ae-87a8-f115283a153c
-- title:
--   Clocx: is Local Hom of irreducible
-- statement:
--   The Clocx construction uses the is Local Hom of irreducible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRankFormMinimalTuplesAtClosedPoint.lean#L144-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRankFormMinimalTuplesAtClosedPoint.lean#L144-L152

import Mathlib
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_80.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelTraitCharacterGroupFinrankLeGenusThree
import Definitions.hex_0a.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNoetherianRingStalk
import Definitions.hex_3f.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagOfMatRel
import Definitions.hex_93.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndCharExistsOfIsMonHom
import Definitions.hex_99.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EssFiniteTypeIntStalk
import Definitions.hex_06.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMatEnd
import Definitions.hex_78.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BetaPos
import Definitions.hex_e2.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSurjectiveDiagonalLatticeMapTraitStatement
import Definitions.hex_34.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMinimalPsiCoordinateAssociatedFourierPowerStatement
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_9d.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeeperThetaValueGaloisConjugateExtension
import Definitions.hex_07.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsSemiAbelianOfGenericAbelianOfClosedIsGt
import Definitions.hex_30.hex_c4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_PullGt
import Definitions.hex_51.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRankFormMinimalTuplesAtClosedPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Clocx

theorem GlobalTheory.Poinc.Clocx.isLocalHom_of_irreducible {V V' : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [CommRing V']
    (h : V →+* V') {ϖ : V} (hϖ : Irreducible ϖ) (hh : Irreducible (h ϖ)) : IsLocalHom h := by sorry
