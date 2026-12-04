-- Prove2me | Theorems.hex_77.hex_b0.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_transfer_smooth_of_regularity
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.transfer_smooth_of_regularity
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:05:47.486135+00:00
-- url     : https://prove2.me/theorems/77b05fd7-18f5-55e4-a2ba-a388fa7656cb
-- title:
--   Smooth Transfer Regularity: transfer smooth of regularity
-- statement:
--   The Smooth Transfer Regularity construction uses the transfer smooth of regularity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TransferSmoothOfRegularity.lean#L54-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TransferSmoothOfRegularity.lean#L54-L76

import Definitions.hex_56.hex_84.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJfSDistEigen
import Definitions.hex_0a.hex_2f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGradedRegFFM
import Definitions.hex_ff.hex_ae.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferSmoothOfRegularity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.transfer_smooth_of_regularity (hR : GRegJ) : JfSmoothBuilt := by sorry
