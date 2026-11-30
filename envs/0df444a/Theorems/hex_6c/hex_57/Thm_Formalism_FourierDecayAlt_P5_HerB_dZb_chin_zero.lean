-- Prove2me | Theorems.hex_6c.hex_57.Thm_Formalism_FourierDecayAlt_P5_HerB_dZb_chin_zero
-- name    : Formalism.FourierDecayAlt.P5.HerB.dZb_chin_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:34:16.049415+00:00
-- url     : https://prove2.me/theorems/6c574b9a-daf1-5493-a529-f56321606ee4
-- title:
--   Her B: d Zb chin zero
-- statement:
--   The Her B construction uses the d Zb chin zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ExistsFderivChiBound.lean#L128-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ExistsFderivChiBound.lean#L128-L131

import Definitions.hex_ab.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TendstoIntUv
import Definitions.hex_20.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFderivChiBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P5.HerB.dZb_chin_zero (n : ℕ) (w : ℂ) (hw : ‖w‖ < (n : ℝ) + 1) : NF.dZb (chin n) w = 0 := by sorry
