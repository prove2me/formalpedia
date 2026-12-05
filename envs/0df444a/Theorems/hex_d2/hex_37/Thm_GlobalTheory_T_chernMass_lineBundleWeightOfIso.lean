-- Prove2me | Theorems.hex_d2.hex_37.Thm_GlobalTheory_T_chernMass_lineBundleWeightOfIso
-- name    : GlobalTheory.T.chernMass_lineBundleWeightOfIso
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T23:21:48.412583+00:00
-- url     : https://prove2.me/theorems/d2377fe3-1a11-57d3-9435-bcd772737a8a
-- title:
--   T: chern Mass line Bundle Weight Of Iso
-- statement:
--   The T construction uses the chern Mass line Bundle Weight Of Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernMassLineBundleWeightOfIsoStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernMassLineBundleWeightOfIsoStatement.lean#L13-L14

import Mathlib
import Definitions.hex_f0.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernMassLineBundleWeightOfIso
import Mathlib
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_44.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernMassLineBundleWeightOfIsoStatement
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_2f.hex_45.Thm_GlobalTheory_WeightFamily_Reading_Isometric_ofIso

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

theorem GlobalTheory.T.chernMass_lineBundleWeightOfIso : ∀ (Y : Var ℂ) (L A : LB Y.X) (φ : Weight Y.str (RingHom.id ℂ) L) (hA : A.IsLB) (w : L.Iso A) (hw : w.IsGen), φ.IsCInf → (φ.ofIso hA w hw).IsCInf ∧ Weight.chernInt (φ.ofIso hA w hw) Y.dim Set.univ (fun _ => 1) = Weight.chernInt φ Y.dim Set.univ (fun _ => 1) := by sorry
