-- Prove2me | Theorems.hex_56.hex_f5.Thm_GlobalTheory_T_exists_finite_topologicalKrullDim_diff_open_lt
-- name    : GlobalTheory.T.exists_finite_topologicalKrullDim_diff_open_lt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:38:06.866674+00:00
-- url     : https://prove2.me/theorems/56f59547-685e-5574-b3c0-718ea1ad873b
-- title:
--   T: exists finite topological Krull Dim diff open lt
-- statement:
--   The T construction uses the exists finite topological Krull Dim diff open lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteTopologicalKrullDimDiffOpenLtStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteTopologicalKrullDimDiffOpenLtStatement.lean#L13-L14

import Mathlib
import Definitions.hex_4d.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteTopologicalKrullDimDiffOpenLt
import Mathlib
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_68.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteTopologicalKrullDimDiffOpenLtStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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

theorem GlobalTheory.T.exists_finite_topologicalKrullDim_diff_open_lt : ∀ (T : Type) [TopologicalSpace T] [NoetherianSpace T] [QuasiSober T] [T0Space T] (Z : Set T), IsClosed Z → ∃ S : Set T, S.Finite ∧ ∀ U : Set T, IsOpen U → S ⊆ U → ∀ d : ℕ, (topologicalKrullDim Z < (d + 1 : ℕ) → topologicalKrullDim (Z \ U : Set T) < (d : ℕ)) := by sorry
