-- Prove2me | Theorems.hex_c0.hex_5c.Thm_GlobalTheory_T_LevelCoverSt_holds
-- name    : GlobalTheory.T.LevelCoverSt_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:37:05.177201+00:00
-- url     : https://prove2.me/theorems/c05cd4f0-e3aa-57c5-9fa3-31ccfd895ee6
-- title:
--   T: Level Cover St holds
-- statement:
--   The T construction uses the Level Cover St holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LevelCoverStHoldsStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LevelCoverStHoldsStatement.lean#L13-L14

import Mathlib
import Definitions.hex_36.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LevelCoverStHolds
import Mathlib
import Definitions.hex_87.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrData
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ea.hex_36.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_MemEigSpOfMemHtDual
import Definitions.hex_83.hex_16.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_LevelCoverSt
import Definitions.hex_47.hex_d6.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFullLevelAt
import Definitions.hex_4c.hex_09.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LevelCoverStHoldsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.XR
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.LevelCoverSt_holds : GlobalTheory.CompanionTheory.Ar.XR.LevelCoverSt := by sorry
