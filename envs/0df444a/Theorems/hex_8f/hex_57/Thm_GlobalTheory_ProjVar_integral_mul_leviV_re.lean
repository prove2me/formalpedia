-- Prove2me | Theorems.hex_8f.hex_57.Thm_GlobalTheory_ProjVar_integral_mul_leviV_re
-- name    : GlobalTheory.ProjVar.integral_mul_leviV_re
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T18:27:05.643657+00:00
-- url     : https://prove2.me/theorems/8f5760ef-b9e2-5044-86d8-38c196522fb5
-- title:
--   Proj Var: integral mul levi V re
-- statement:
--   The Proj Var construction uses the integral mul levi V re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IntegralMulFderivOfTsupport.lean#L85-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IntegralMulFderivOfTsupport.lean#L85-L108

import Mathlib
import Definitions.hex_75.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemEqnSetOmegaCoeff
import Definitions.hex_ce.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrictPosOfExists
import Definitions.hex_68.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralMulFderivOfTsupport
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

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

theorem GlobalTheory.ProjVar.integral_mul_leviV_re (hO : IsOpen O) (hu : ContDiffOn ℝ 2 u O)
    (hχ : ContDiff ℝ 2 χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ O) (ξ : Fin D → ℂ) :
    ∫ v, u v * (leviV D (fun w => (χ w : ℂ)) v ξ).re =
      ∫ v, (leviV D (fun w => (u w : ℂ)) v ξ).re * χ v := by sorry
