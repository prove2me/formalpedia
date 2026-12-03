-- Prove2me | Theorems.hex_4f.hex_00.Thm_Formalism_FourierDecayAlt_P_RadicalReductionOperator_locLog
-- name    : Formalism.FourierDecayAlt.P.RadicalReductionOperator.locLog
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:49:00.050414+00:00
-- url     : https://prove2.me/theorems/4f00cdb2-6cef-5320-b23e-e4ac95e22774
-- title:
--   Radical Reduction Operator: loc Log
-- statement:
--   The Radical Reduction Operator construction uses the loc Log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadicalReductionOperator.lean#L31-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadicalReductionOperator.lean#L31-L40

import Definitions.hex_e4.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalReductionUnitary
import Definitions.hex_99.hex_a1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalReductionOperator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.RadicalReductionOperator
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.RadicalReductionOperator.locLog : NFRadRedR.LocLog := by sorry
