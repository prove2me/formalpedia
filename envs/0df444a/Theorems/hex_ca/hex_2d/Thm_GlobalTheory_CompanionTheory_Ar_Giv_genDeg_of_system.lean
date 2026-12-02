-- Prove2me | Theorems.hex_ca.hex_2d.Thm_GlobalTheory_CompanionTheory_Ar_Giv_genDeg_of_system
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.genDeg_of_system
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:50:07.677808+00:00
-- url     : https://prove2.me/theorems/ca2d3e24-fecd-57f1-9dd6-4ac9a628f4d7
-- title:
--   Giv: gen Deg of system
-- statement:
--   The Giv construction uses the gen Deg of system property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/GenericDegreeOfArithSystem.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/GenericDegreeOfArithSystem.lean#L13-L15

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_75.hex_43.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenericDegreeOfProjectionAndFibreDimStatement
import Definitions.hex_b0.hex_72.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CoordinateProjectionOfArithSystemStatement
import Definitions.hex_f3.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FibreDim
import Definitions.hex_38.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenericDegreeOfArithSystem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv

theorem GlobalTheory.CompanionTheory.Ar.Giv.genDeg_of_system (h : ReciprocityTheory.ChartRestriction.G.Geo.ArithIntersectionSystemStatement) :
    GenDegStatement := by sorry
