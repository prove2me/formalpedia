-- Prove2me | Theorems.hex_7e.hex_98.Thm_GlobalTheory_LowDat_LowObj_rho_eq
-- name    : GlobalTheory.LowDat.LowObj.rho_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T00:56:37.960257+00:00
-- url     : https://prove2.me/theorems/7e9857ef-0a9f-5bca-96bf-1573f90cad30
-- title:
--   Low Obj: rho eq
-- statement:
--   The Low Obj construction uses the rho eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLowerObjectAbelianPartTateIsometry.lean#L165-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLowerObjectAbelianPartTateIsometry.lean#L165-L167

import Mathlib
import Definitions.hex_dd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltGraded
import Definitions.hex_6c.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbPartActIsAdj
import Definitions.hex_f8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormallyUnramifiedEtaleCompletion
import Definitions.hex_cd.hex_12.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsSymmetricOfSymmetryGenerator
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_61.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsEqNsmul
import Definitions.hex_8c.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RankMulFinrank
import Definitions.hex_c6.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionSectionExtendsAbLocus
import Definitions.hex_bf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DeterminantConditionSpreadsOfDensePoints
import Definitions.hex_db.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AdmBaseOfCompleteDvr
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LinearUniformisationTorsionIsomorphism
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_6f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelObjectLoweredLevel
import Definitions.hex_08.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelPointsCompatOfTateIsometriesStatement
import Definitions.hex_64.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGradedTateIsoLowerDatumStatement
import Definitions.hex_19.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateIsoSpreadGenericNoetherianDomainStatement
import Definitions.hex_82.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLowerObjectAbelianPartTateIsometry
import Theorems.hex_ed.hex_da.Thm_Formalism_HC_Der_Rd_rho_eq
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LowDat GlobalTheory.LowDat.LowObj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]

theorem GlobalTheory.LowDat.LowObj.rho_eq (l : Level H) (c : Coeff l) :
    (IntermediateField.inclusion (ka_le l c)) (baseKA (lowLevel l)).ρ = (IntermediateField.inclusion c.le) (baseKA l).ρ := by sorry
