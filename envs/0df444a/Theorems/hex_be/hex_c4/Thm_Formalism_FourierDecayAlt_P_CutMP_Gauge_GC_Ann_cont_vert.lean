-- Prove2me | Theorems.hex_be.hex_c4.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_Ann_cont_vert
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.Ann.cont_vert
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T07:11:56.329801+00:00
-- url     : https://prove2.me/theorems/bec453b6-e693-5424-82ab-865014f5a72b
-- title:
--   Ann: cont vert
-- statement:
--   The Ann construction uses the cont vert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ImCircleIntegral.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ImCircleIntegral.lean#L15-L17

import Definitions.hex_ea.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThetaAtBasePointZero
import Definitions.hex_bc.hex_0d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ImCircleIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Filter Topology Complex MeasureTheory intervalIntegral
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.Ann
noncomputable section
variable {TT : ℝ} {α : ℂ → ℂ}

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.Ann.cont_vert (hTT : 0 ≤ TT) (hα : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) α (An TT)) :
    Continuous fun θ : ℝ => bet α (x0 TT + (θ : ℂ) * I) := by sorry
