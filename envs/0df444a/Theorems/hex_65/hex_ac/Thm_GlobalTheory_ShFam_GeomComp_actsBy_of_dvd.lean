-- Prove2me | Theorems.hex_65.hex_ac.Thm_GlobalTheory_ShFam_GeomComp_actsBy_of_dvd
-- name    : GlobalTheory.ShFam.GeomComp.actsBy_of_dvd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T01:31:29.78858+00:00
-- url     : https://prove2.me/theorems/65ac8c51-7c5f-54d7-bcc7-d216f8dfc8c3
-- title:
--   Geom Comp: acts By of dvd
-- statement:
--   The Geom Comp construction uses the acts By of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FnAlgClosedOfFixedPoints.lean#L24-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FnAlgClosedOfFixedPoints.lean#L24-L40

import Mathlib
import Definitions.hex_f0.hex_88.Def_Formalism_LocalToGlobal_ProjectiveLattices_MulCMemSec
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_56.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsometryOfConjSplit
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitLatOfOneOne
import Definitions.hex_e4.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsComplexLinearOfPureTypes
import Definitions.hex_31.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HermitianLatticeSignatureSplitOfDefinite
import Definitions.hex_3f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSplitPureTypePeriodOfSignatureSplit
import Definitions.hex_1a.hex_02.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PermutesPeriodSpacesIdOfFixesCmCurveTorsion
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CoefficientFieldAlgClosedInFunctionFieldsOfPerio
import Definitions.hex_e9.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModuliConsequenceOfAbelianSchemeLaws
import Definitions.hex_3d.hex_82.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FnAlgClosedOfFixedPoints
import Theorems.hex_43.hex_7a.Thm_GlobalTheory_CompRatModel_actsBy_of_dvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType
open scoped CategoryTheory.Obj
open GlobalTheory.CompRat (Curve wC wE IsSplit FixesCurve CurveOver SplitLat)
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.GeomComp
open GlobalTheory.AnyLevel
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.ShFam.GeomComp.actsBy_of_dvd {C : Curve H} {τ : ℂ ≃+* ℂ} {io : C.P.A.left ⟶ C.P.A.left} {m n : ℕ} (hn : n ≠ 0) (h : m ∣ n)
    {s : ℤ × ℤ} (hC : C.ActsBy τ io n s) : C.ActsBy τ io m s := by sorry
