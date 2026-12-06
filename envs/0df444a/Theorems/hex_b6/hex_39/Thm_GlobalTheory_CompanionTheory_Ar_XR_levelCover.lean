-- Prove2me | Theorems.hex_b6.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_XR_levelCover
-- name    : GlobalTheory.CompanionTheory.Ar.XR.levelCover
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:30:13.604016+00:00
-- url     : https://prove2.me/theorems/b639e2a6-e914-56ab-a1e3-ec18a7bb7a05
-- title:
--   XR: level Cover
-- statement:
--   The XR construction uses the level Cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LevelCoverStHolds.lean#L66-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LevelCoverStHolds.lean#L66-L95

import Mathlib
import Definitions.hex_87.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrData
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ea.hex_36.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_MemEigSpOfMemHtDual
import Definitions.hex_83.hex_16.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_LevelCoverSt
import Definitions.hex_47.hex_d6.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFullLevelAt
import Definitions.hex_f2.hex_89.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointNormalCoordsStatement
import Definitions.hex_66.hex_be.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFullLevelFiniteExtensionStatement
import Definitions.hex_e2.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFiniteNormalModelOfResidueFiniteStatement
import Definitions.hex_3a.hex_de.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FullLevelGenericCoverStatement
import Definitions.hex_fe.hex_de.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveOverRestrictIntStatement
import Definitions.hex_36.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LevelCoverStHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.XR

theorem GlobalTheory.CompanionTheory.Ar.XR.levelCover : LevelCoverSt := by sorry
