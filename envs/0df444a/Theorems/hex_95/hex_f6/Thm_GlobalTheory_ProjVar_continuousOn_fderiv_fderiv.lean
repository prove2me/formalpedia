-- Prove2me | Theorems.hex_95.hex_f6.Thm_GlobalTheory_ProjVar_continuousOn_fderiv_fderiv
-- name    : GlobalTheory.ProjVar.continuousOn_fderiv_fderiv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T18:27:22.251368+00:00
-- url     : https://prove2.me/theorems/95f69eb6-e8e0-5ec5-9d7e-0f3afb61a12c
-- title:
--   Proj Var: continuous On fderiv fderiv
-- statement:
--   The Proj Var construction uses the continuous On fderiv fderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IntegralMulFderivOfTsupport.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IntegralMulFderivOfTsupport.lean#L53-L56

import Mathlib
import Definitions.hex_75.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemEqnSetOmegaCoeff
import Definitions.hex_ce.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrictPosOfExists
import Definitions.hex_68.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralMulFderivOfTsupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y
open MeasureTheory
open GlobalTheory.Points GlobalTheory.TopForm GlobalTheory.ChartGlue GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.CxPts
open scoped ContDiff
open GlobalTheory GlobalTheory.ProjVar
variable {D : ℕ} {O : Set (V D)} {u χ : V D → ℝ}

theorem GlobalTheory.ProjVar.continuousOn_fderiv_fderiv (hO : IsOpen O) (hu : ContDiffOn ℝ 2 u O) (a : V D) :
    ContinuousOn (fun v => fderiv ℝ (fderiv ℝ u) v a a) O := by sorry
