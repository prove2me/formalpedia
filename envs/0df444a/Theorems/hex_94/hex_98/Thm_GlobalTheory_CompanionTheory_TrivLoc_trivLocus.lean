-- Prove2me | Theorems.hex_94.hex_98.Thm_GlobalTheory_CompanionTheory_TrivLoc_trivLocus
-- name    : GlobalTheory.CompanionTheory.TrivLoc.trivLocus
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:03:10.596249+00:00
-- url     : https://prove2.me/theorems/94986753-623d-5f7b-b108-f9ba4641439f
-- title:
--   Triv Loc: triv Locus
-- statement:
--   The Triv Loc construction uses the triv Locus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedOfFunctor.lean#L47-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedOfFunctor.lean#L47-L56

import Mathlib
import Definitions.hex_aa.hex_13.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_LeftZeroDuality_H1StructureDimLe
import Definitions.hex_7c.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPowMulOfAway
import Definitions.hex_20.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalPropertyAffineIdealCriterionStatement
import Definitions.hex_80.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineIdealLocusCriterionStatement
import Definitions.hex_b2.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TrivialLocusLocalToGlobalStatement
import Definitions.hex_c8.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperIntegralPerfectFamilyExistsStatement
import Definitions.hex_1e.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeometricallyIntegralGlobalFunctionsConstantStatement
import Definitions.hex_67.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedOfFunctor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual PositivityTheory.ObstructionTrivialLocus GlobalTheory.CompanionTheory.TrivLoc
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TrivLoc

theorem GlobalTheory.CompanionTheory.TrivLoc.trivLocus : TrivLocus := by sorry
