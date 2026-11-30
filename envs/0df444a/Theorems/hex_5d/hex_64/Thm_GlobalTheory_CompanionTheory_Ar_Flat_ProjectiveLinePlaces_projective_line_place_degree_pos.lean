-- Prove2me | Theorems.hex_5d.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ProjectiveLinePlaces_projective_line_place_degree_pos
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.ProjectiveLinePlaces.projective_line_place_degree_pos
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:45:54.640023+00:00
-- url     : https://prove2.me/theorems/5d647e82-6b4c-5b3c-8038-d0eed5e4780b
-- title:
--   Projective Line Places: projective line place degree pos
-- statement:
--   The Projective Line Places construction uses the projective line place degree pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/ProjectiveLinePlaceTrivialOnConstants.lean#L99-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/ProjectiveLinePlaceTrivialOnConstants.lean#L99-L106

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_ee.hex_ec.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsCoordsAtOfCoordTie
import Definitions.hex_b8.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ZarhinBundleKernelFirstCoordEquations
import Definitions.hex_b2.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOneOfChartGenerators
import Definitions.hex_3f.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ProjectiveLinePlaceTrivialOnConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ProjectiveLinePlaces
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
open IsDedekindDomain Polynomial Crv.Inhab
open scoped Classical
variable (k : Type) [Field k]

theorem GlobalTheory.CompanionTheory.Ar.Flat.ProjectiveLinePlaces.projective_line_place_degree_pos (i : (projLine k).I) : 0 < (projLine k).w i := by sorry
