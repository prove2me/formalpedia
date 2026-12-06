-- Prove2me | Theorems.hex_70.hex_84.Thm_GlobalTheory_UU_exists_unif_of_fe_one
-- name    : GlobalTheory.UU.exists_unif_of_fe_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:35:17.327001+00:00
-- url     : https://prove2.me/theorems/70842db3-8535-57b5-a2fa-ff3a1d1e134a
-- title:
--   UU: exists unif of fe one
-- statement:
--   The UU construction uses the exists unif of fe one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsUniformisationOfFunctionalEquationDegreeOn.lean#L23-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsUniformisationOfFunctionalEquationDegreeOn.lean#L23-L31

import Mathlib
import Definitions.hex_49.hex_04.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpBijOfMatchStatement
import Definitions.hex_aa.hex_88.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsExpFOfFam
import Definitions.hex_2c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FiniteExponentBaseChangeFieldStatement
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FunctionalEquationAllDegreesAlgebraicClosureStatement
import Definitions.hex_13.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GmResPull
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_0a.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SameB
import Definitions.hex_85.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniformisationOfFunctionalEquationDegreeOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
open GlobalTheory GlobalTheory.UU

theorem GlobalTheory.UU.exists_unif_of_fe_one : Laws → Laws2 → ∀ (V : Type) [CommRing V] [IsDomain V] [IsLocalRing V], CDVR V → ∀ (D : DegData V (IsLocalRing.maximalIdeal V)) (A : PolAV (Spec (CommRingCat.of (FractionRing V)))) (G : Over (Spec (CommRingCat.of V))) [GrpObj G] [IsCommMonObj G] (U : PreU (IsLocalRing.maximalIdeal V) D.toPre A G), U.FE (Kbar V) 1 → ∃ U' : Unif (IsLocalRing.maximalIdeal V) D A G, Match U U'.toUnifPre := by sorry
