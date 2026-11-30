-- Prove2me | Theorems.hex_cf.hex_30.Thm_GlobalTheory_ZJ_Core_nonempty_law_of_hasTests_of_indep
-- name    : GlobalTheory.ZJ.Core.nonempty_law_of_hasTests_of_indep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:16:08.111446+00:00
-- url     : https://prove2.me/theorems/cf3020b3-d572-5b3c-a77f-3862f036530f
-- title:
--   Core: nonempty law of has Tests of indep
-- statement:
--   The Core construction uses the nonempty law of has Tests of indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NonemptyLawOfHasTestsOfIndep.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/NonemptyLawOfHasTestsOfIndep.lean#L18-L25

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_b9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FibreEqSpecialFibreOfReductionIndepStatement
import Definitions.hex_76.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SmoothOfRelativeDimensionGroupSchemeOfTestsStatement
import Definitions.hex_78.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TestCartOfSpecialFibreSurjectiveStatement
import Definitions.hex_bd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FibreLawOfTestCartesianStatement
import Definitions.hex_0e.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAddExtensionStatement
import Definitions.hex_82.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsInverseExtensionProperClosureStatement
import Definitions.hex_e5.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyLawAbelianSchemeProperClosureStatement
import Definitions.hex_40.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyLawOfHasTestsOfIndep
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
open GlobalTheory GlobalTheory.ZJ

theorem GlobalTheory.ZJ.Core.nonempty_law_of_hasTests_of_indep :
    ∀ C : Core, C.HasTests → C.Indep → Nonempty C.Law := by sorry
