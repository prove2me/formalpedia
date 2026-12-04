-- Prove2me | Theorems.hex_89.hex_17.Thm_GlobalTheory_LN_pelSt_holds
-- name    : GlobalTheory.LN.pelSt_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T17:45:04.571322+00:00
-- url     : https://prove2.me/theorems/891777b2-14e3-5996-b438-ec24c5492dae
-- title:
--   LN: pel St holds
-- statement:
--   The LN construction uses the pel St holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/LinearUniformisationTriplesTorsion.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/LinearUniformisationTriplesTorsion.lean#L18-L20

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_93.hex_98.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PelSt
import Definitions.hex_22.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UniformizationLawsAndExpansionStatementsStatement
import Definitions.hex_cb.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTripleLinearTorsionIso
import Definitions.hex_5d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LinearUniformisationTriplesTorsion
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
open GlobalTheory GlobalTheory.LN
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField

theorem GlobalTheory.LN.pelSt_holds : _root_.GlobalTheory.LN.PelSt := by sorry
