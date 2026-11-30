-- Prove2me | Theorems.hex_68.hex_09.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_Ann_vert_mem
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.Ann.vert_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T07:13:28.479686+00:00
-- url     : https://prove2.me/theorems/6809975f-7108-40df-bc60-7ac071fc4433
-- title:
--   Ann: vert mem
-- statement:
--   The Ann construction uses the vert mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ThetaAtBasePointZero.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ThetaAtBasePointZero.lean#L20-L24

import Definitions.hex_b1.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BasePointMemHalfPlane
import Definitions.hex_ea.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThetaAtBasePointZero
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

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.Ann.vert_mem (hTT : 0 ≤ TT) (θ : ℝ) : x0 TT + (θ : ℂ) * I ∈ Hh TT := by sorry
