-- Prove2me | Theorems.hex_ca.hex_64.Thm_GlobalTheory_T_projectiveSpace_integral_smooth_projective_dim
-- name    : GlobalTheory.T.projectiveSpace_integral_smooth_projective_dim
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:09:04.978479+00:00
-- url     : https://prove2.me/theorems/ca64a2c2-c2de-583e-833b-48cca71a47d7
-- title:
--   T: projective Space integral smooth projective dim
-- statement:
--   The T construction uses the projective Space integral smooth projective dim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveSpaceIntegralSmoothProjectiveDimStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveSpaceIntegralSmoothProjectiveDimStatement.lean#L13-L14

import Mathlib
import Definitions.hex_59.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveSpaceIntegralSmoothProjectiveDim
import Mathlib
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_21.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveSpaceIntegralSmoothProjectiveDimStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.ProjVar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.projectiveSpace_integral_smooth_projective_dim : ∀ (k : Type) [Field k] (N : ℕ), IsIntegral (PSpace k N) ∧ topologicalKrullDim (PSpace k N) = N ∧ IsProjOver (PSpace.str k N) ∧ SmoothOfRelativeDimension N (PSpace.str k N) := by sorry
