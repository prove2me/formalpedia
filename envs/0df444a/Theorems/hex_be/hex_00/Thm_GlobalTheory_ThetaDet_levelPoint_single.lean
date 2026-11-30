-- Prove2me | Theorems.hex_be.hex_00.Thm_GlobalTheory_ThetaDet_levelPoint_single
-- name    : GlobalTheory.ThetaDet.levelPoint_single
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:59:50.310507+00:00
-- url     : https://prove2.me/theorems/be0008b4-b13d-5431-958d-cec78bfd2e58
-- title:
--   Theta Det: level Point single
-- statement:
--   The Theta Det construction uses the level Point single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/ThetaPointDeterminesPolarisedLevel.lean#L79-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/ThetaPointDeterminesPolarisedLevel.lean#L79-L84

import Mathlib
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_88.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_VanishingIdealConePrimeHomogeneous
import Definitions.hex_53.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsHomogenisation
import Definitions.hex_17.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HilbEqFinrankQuotPiece
import Definitions.hex_87.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EqOfValHomEq
import Definitions.hex_12.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsIntegralOfIsAbelianSchemeField
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily
import Definitions.hex_4d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsIndepSections
import Definitions.hex_d3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_DegreeFormsDimensionAbelianConeLe
import Definitions.hex_77.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_MemVanishingIdealOfFormVanishingTorsionStatement
import Definitions.hex_9c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsIsoOfEqualCoordinateConesStatement
import Definitions.hex_0c.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsClosedImmersionOfSpanLinePowerSectionsStatement
import Definitions.hex_fd.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_HomogeneousCoordsOfIsValueAtFrameStatement
import Definitions.hex_00.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ThetaFamilyOriginGermOfMultiplicationStatement
import Definitions.hex_c0.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_LbIsoPullOfHomPreservingCoordinatesStatement
import Definitions.hex_8f.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ThetaPtSupportMeetsEveryCosetStatement
import Definitions.hex_70.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_LevelBasisEqOfSameThetaPtStatement
import Definitions.hex_f2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsLevelThetaPtOfPolarisedIsoStatement
import Definitions.hex_20.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ThetaPointDeterminesPolarisedLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ZH
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ThetaDet

theorem GlobalTheory.ThetaDet.levelPoint_single {S : Scheme.{0}} {P : Out.PolAV S} {M : ℕ} {ze : Γ(S, ⊤)ˣ} (lev : Out.Level P M ze) {g : ℕ}
    (hg : P.g = g) (i : Fin (2 * g)) : levelPoint lev hg (Pi.single i 1) = levelBasis lev hg i := by sorry
