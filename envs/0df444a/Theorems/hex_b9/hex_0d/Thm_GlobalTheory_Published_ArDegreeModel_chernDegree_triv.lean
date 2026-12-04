-- Prove2me | Theorems.hex_b9.hex_0d.Thm_GlobalTheory_Published_ArDegreeModel_chernDegree_triv
-- name    : GlobalTheory.Published.ArDegreeModel.chernDegree_triv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:19:49.606254+00:00
-- url     : https://prove2.me/theorems/b90d3990-b255-5b63-80b7-ff0e28e6b2f0
-- title:
--   Ar Degree Model: chern Degree triv
-- statement:
--   The Ar Degree Model construction uses the chern Degree triv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/ChernDegreePoint.lean#L24-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/ChernDegreePoint.lean#L24-L48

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

theorem GlobalTheory.Published.ArDegreeModel.chernDegree_triv (h : 1 ≤ Y.dim) (c : ℝ) :
    Presents (0 : Y.Dv) (LB.triv Y.X) (fun _ => 1) ∧ (Weight.ofFun (p := Y.str) (σ := σ) fun _ => c).IsCInf ∧
      (Weight.ofFun (p := Y.str) (σ := σ) fun _ => c).ChernIntegrableOn Y.dim Set.univ (fun _ => 1) ∧
      (Weight.ofFun (p := Y.str) (σ := σ) fun _ => c).chernInt Y.dim Set.univ (fun _ => 1) =
        (Y.inter (fun _ => (0 : Y.Dv)) : ℝ) := by sorry
