-- Prove2me | Theorems.hex_8e.hex_9c.Thm_GlobalTheory_ArcCM_DescNum_isPolFibre_of_isPullDeg
-- name    : GlobalTheory.ArcCM.DescNum.isPolFibre_of_isPullDeg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T22:56:56.843274+00:00
-- url     : https://prove2.me/theorems/8e9c9da2-c464-5496-b957-602709bcb19c
-- title:
--   Desc Num: is Pol Fibre of is Pull Deg
-- statement:
--   The Desc Num construction uses the is Pol Fibre of is Pull Deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsCmArcDataDescentNumberField.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsCmArcDataDescentNumberField.lean#L18-L22

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_64.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcDataDescendsPrincipalIdealSubringStatement
import Definitions.hex_67.hex_47.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNumberFieldNormalisedDegenerationDataStatement
import Definitions.hex_a1.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNumberFieldQkPointsComplexDegenerationStatement
import Definitions.hex_0b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsRosatiActionWeilPairingBalancedTriple
import Definitions.hex_8a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolFibreIdCompCancel
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_97.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCmArcDataDescentNumberField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
open GlobalTheory GlobalTheory.ArcCM

theorem GlobalTheory.ArcCM.DescNum.isPolFibre_of_isPullDeg {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {f : R →+* R'}
    {D : Out.DegPre R} {D' : Out.DegPre R'} (p : Out.IsPullDeg f D D') : IsPolFibre f D.P D'.P (prj p) := by sorry
