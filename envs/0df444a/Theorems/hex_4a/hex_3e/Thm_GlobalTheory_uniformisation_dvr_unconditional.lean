-- Prove2me | Theorems.hex_4a.hex_3e.Thm_GlobalTheory_uniformisation_dvr_unconditional
-- name    : GlobalTheory.uniformisation_dvr_unconditional
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T04:41:28.828548+00:00
-- url     : https://prove2.me/theorems/4a3e70e1-0e73-51df-8324-ca9d599cfd38
-- title:
--   Global Theory: uniformisation dvr unconditional
-- statement:
--   The Global Theory construction uses the uniformisation dvr unconditional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/UniformisationCompleteDVR.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/UniformisationCompleteDVR.lean#L19-L22

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_11.hex_98.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ToATotal
import Definitions.hex_19.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisationCompleteDvrOfLawsStatement
import Definitions.hex_e2.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHoldStatement
import Definitions.hex_24.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UniformisationCompleteDVR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField

theorem GlobalTheory.uniformisation_dvr_unconditional : _root_.GlobalTheory.LN.USt := by sorry
