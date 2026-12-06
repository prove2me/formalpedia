-- Prove2me | Theorems.hex_64.hex_76.Thm_GlobalTheory_ChernDegree_inter_const_eq_topSelf_of_presents
-- name    : GlobalTheory.ChernDegree.inter_const_eq_topSelf_of_presents
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T18:53:10.181108+00:00
-- url     : https://prove2.me/theorems/6476acf7-174f-59f3-ba1c-34c9c679c3f0
-- title:
--   Chern Degree: inter const eq top Self of presents
-- statement:
--   The Chern Degree construction uses the inter const eq top Self of presents property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntersectionDivisorEqSelfIntersectionPresented.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntersectionDivisorEqSelfIntersectionPresented.lean#L13-L15

import Mathlib
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_7d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionDivisorEqSelfIntersectionPresented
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
open GlobalTheory GlobalTheory.ChernDegree

theorem GlobalTheory.ChernDegree.inter_const_eq_topSelf_of_presents :
    ∀ (Y : Var ℂ) (Δ : Y.Dv) (L : LB Y.X) (r : L.ι → Y.Fnˣ), L.IsLB → Presents Δ L r → Y.inter (fun _ => Δ) = topSelfIntersection ℂ L Y.dim := by sorry
