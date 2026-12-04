-- Prove2me | Theorems.hex_ba.hex_7f.Thm_GlobalTheory_StdProjChart_bijective_ratio
-- name    : GlobalTheory.StdProjChart.bijective_ratio
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T18:42:25.390721+00:00
-- url     : https://prove2.me/theorems/ba7fbfed-279c-5c5a-8c4c-4f22d0152978
-- title:
--   Std Proj Chart: bijective ratio
-- statement:
--   The Std Proj Chart construction uses the bijective ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsProjSpaceStandardChartFubiniStudy.lean#L266-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsProjSpaceStandardChartFubiniStudy.lean#L266-L287

import Mathlib
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_1a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProjSpaceStandardChartFubiniStudy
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
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.L2DbarEstimates (V)
open scoped GlobalTheory.ProjSpace
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.StdProjChart

theorem GlobalTheory.StdProjChart.bijective_ratio (k : Type) [CommRing k] (N : ℕ) (i : Fin (N + 1)) :
    Function.Bijective (MvPolynomial.eval₂Hom (algX (PSpace.str k N) (ProjSpace.chart k N i))
      (fun a : Fin N => ProjSpace.ratio k N i (i.succAbove a))) := by sorry
