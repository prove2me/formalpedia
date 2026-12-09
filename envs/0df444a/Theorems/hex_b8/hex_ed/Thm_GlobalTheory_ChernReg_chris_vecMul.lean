-- Prove2me | Theorems.hex_b8.hex_ed.Thm_GlobalTheory_ChernReg_chris_vecMul
-- name    : GlobalTheory.ChernReg.chris_vecMul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T17:34:45.356274+00:00
-- url     : https://prove2.me/theorems/b8eda3db-1463-503a-b0e3-6882ef23b29d
-- title:
--   Chern Reg: chris vec Mul
-- statement:
--   The Chern Reg construction uses the chris vec Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ContinuousAndSmul.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ContinuousAndSmul.lean#L56-L58

import Mathlib
import Definitions.hex_18.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalBoundaryMetricData
import Definitions.hex_9e.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_EventuallyDifferentiableAtOfContDiffAtTwo
import Definitions.hex_a6.hex_91.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousAndSmul
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open AlgebraicGeometry CategoryTheory Matrix MeasureTheory Set Complex
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.L2DbarEstimates GlobalTheory.CxPts GlobalTheory.ShFam
open scoped ContDiff
open GlobalTheory GlobalTheory.ChernReg
variable {d : ℕ}

theorem GlobalTheory.ChernReg.chris_vecMul {b : V d → Matrix (Fin d) (Fin d) ℂ} {z : V d} (h : IsUnit (b z).det) (ξ : V d) :
    (christoffel b z ξ).ofLp ᵥ* b z = ξ.ofLp ᵥ* Matrix.of fun k l => del (fun v => b v k l) z ξ := by sorry
