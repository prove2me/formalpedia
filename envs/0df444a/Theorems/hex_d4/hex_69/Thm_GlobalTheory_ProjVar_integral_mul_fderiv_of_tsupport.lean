-- Prove2me | Theorems.hex_d4.hex_69.Thm_GlobalTheory_ProjVar_integral_mul_fderiv_of_tsupport
-- name    : GlobalTheory.ProjVar.integral_mul_fderiv_of_tsupport
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T18:27:05.595462+00:00
-- url     : https://prove2.me/theorems/d46964fd-6254-5373-beb5-af3bd09ace26
-- title:
--   Proj Var: integral mul fderiv of tsupport
-- statement:
--   The Proj Var construction uses the integral mul fderiv of tsupport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IntegralMulFderivOfTsupport.lean#L34-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IntegralMulFderivOfTsupport.lean#L34-L45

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

theorem GlobalTheory.ProjVar.integral_mul_fderiv_of_tsupport (hO : IsOpen O) (hu : ContDiffOn ℝ 1 u O)
    (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ O) (a : V D) :
    ∫ v, u v * fderiv ℝ χ v a = -∫ v, fderiv ℝ u v a * χ v := by sorry
