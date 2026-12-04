-- Prove2me | Theorems.hex_71.hex_d3.Thm_GlobalTheory_Published_ArDegreeModel_chernDegree_point
-- name    : GlobalTheory.Published.ArDegreeModel.chernDegree_point
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:44:33.117019+00:00
-- url     : https://prove2.me/theorems/71d3fbcf-622c-5b6d-8a0d-18fba8f59946
-- title:
--   Ar Degree Model: chern Degree point
-- statement:
--   The Ar Degree Model construction uses the chern Degree point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/ChernDegreePoint.lean#L87-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/ChernDegreePoint.lean#L87-L111

import Mathlib
import Definitions.hex_16.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ArBirational_e57ed7bed4c64c7a
import Definitions.hex_95.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSmallSecTrivShift
import Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
import Definitions.hex_85.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqGenericPoint
import Definitions.hex_52.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ChernDegreePoint_f11e9be2d82b1ae3
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.ArDegreeModel
variable {F : Type} [Field F] (Y : Var F) (σ : F →+* ℂ)

theorem GlobalTheory.Published.ArDegreeModel.chernDegree_point (Δ : (proj F 0).Dv) (L : LB (proj F 0).X) (φ : Weight (proj F 0).str σ L) (h : φ.IsCInf) :
    φ.ChernIntegrableOn 0 Set.univ (fun _ => 1) ∧
      φ.chernInt 0 Set.univ (fun _ => 1) = ((proj F 0).inter (fun _ => Δ) : ℝ) := by sorry
