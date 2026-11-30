-- Prove2me | Theorems.hex_83.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ProjectiveLinePlaces_chartEval_ratio
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.ProjectiveLinePlaces.chartEval_ratio
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:37:29.475659+00:00
-- url     : https://prove2.me/theorems/83b98176-b3d2-4ea4-ae44-0a184e5c4bf5
-- title:
--   Projective Line Places: chart Eval ratio
-- statement:
--   The Projective Line Places construction uses the chart Eval ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/ProjectiveLinePlaceTrivialOnConstants.lean#L283-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/ProjectiveLinePlaceTrivialOnConstants.lean#L283-L284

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
open MvPolynomial HomogeneousLocalization ProjCoord
attribute [local instance] MvPolynomial.gradedAlgebra
variable {o κ Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]

theorem GlobalTheory.CompanionTheory.Ar.Flat.ProjectiveLinePlaces.chartEval_ratio (x : κ → Ω) (c j : κ) (hc : x c ≠ 0) :
    chartEval (o := o) x c hc (ratio c j) = x j / x c := by sorry
