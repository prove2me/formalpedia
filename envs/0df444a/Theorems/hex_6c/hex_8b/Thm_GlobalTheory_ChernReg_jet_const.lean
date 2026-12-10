-- Prove2me | Theorems.hex_6c.hex_8b.Thm_GlobalTheory_ChernReg_jet_const
-- name    : GlobalTheory.ChernReg.jet_const
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T17:45:55.2395+00:00
-- url     : https://prove2.me/theorems/6c8bdd9b-e54c-5ace-ad13-089ae5f7ff61
-- title:
--   Chern Reg: jet const
-- statement:
--   The Chern Reg construction uses the jet const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ContinuousAndSmul.lean#L74-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ContinuousAndSmul.lean#L74-L77

import Mathlib
import Definitions.hex_18.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalBoundaryMetricData
import Definitions.hex_9e.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_EventuallyDifferentiableAtOfContDiffAtTwo
import Definitions.hex_a6.hex_91.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousAndSmul
import Theorems.hex_b7.hex_01.Thm_GlobalTheory_FibreDeriv_jet_const
import Theorems.hex_c1.hex_06.Thm_GlobalTheory_TangentOrigin_jet_const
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
variable (b : V d → Matrix (Fin d) (Fin d) ℂ)

theorem GlobalTheory.ChernReg.jet_const (b : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) : jet (fun _ => b) (n + 2) = fun _ => 0 := by sorry
