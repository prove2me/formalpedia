-- Prove2me | Theorems.hex_69.hex_31.Thm_GlobalTheory_PsiCompare_levelOneEq_of_fam
-- name    : GlobalTheory.PsiCompare.levelOneEq_of_fam
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:48:20.616969+00:00
-- url     : https://prove2.me/theorems/6931dea5-dcfe-594e-a195-c75ded5f2535
-- title:
--   Psi Compare: level One Eq of fam
-- statement:
--   The Psi Compare construction uses the level One Eq of fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/UniformisationTrivialisationsCorrespond.lean#L35-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/UniformisationTrivialisationsCorrespond.lean#L35-L63

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_38.hex_38.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsAtTransport
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HasBasisOfBasis
import Definitions.hex_1b.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CombEqZeroIffExpansionCombEqZero
import Definitions.hex_dc.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RigidifiedIsoRespectsCubeAndSymmetry
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_d8.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralOfPullAl
import Definitions.hex_49.hex_20.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionIntegralSectionIntegralNoetherianLocal
import Definitions.hex_e0.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecIsMulOfSval
import Definitions.hex_c0.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTrivialisationsCorrespond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.PsiCompare
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
variable {R : Type} [CommRing R] [IsDomain R]

theorem GlobalTheory.PsiCompare.levelOneEq_of_fam (hG : GlobalFnsSt) {D : DegPre R} (hB : D.TauBimult) (E : Fam D (FractionRing R) 1)
    (g : ∀ α : D.X, D.SecB 1 α)
    (hg : ∀ α, GeneratorPullback.SecScal D.P.L (DegPre.famφ D (FractionRing R) α) (DegPre.famε 1) (E.s α) (D.famφB α)
      (DegPre.famε 1) (g α) (DegPre.prB D (FractionRing R)).left 1) : LevelOneEq D g := by sorry
