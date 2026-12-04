-- Prove2me | Theorems.hex_7a.hex_2a.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_ChartCovPf_bqL_apply
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.ChartCovPf.bqL_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:31:31.223864+00:00
-- url     : https://prove2.me/theorems/7a2af686-75aa-5a63-aa8c-9b84d44dfd12
-- title:
--   Chart Cov Pf: bq L apply
-- statement:
--   The Chart Cov Pf construction uses the bq L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ChartCovarianceHolds.lean#L28-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ChartCovarianceHolds.lean#L28-L28

import Definitions.hex_38.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartEqsOfParts
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_4e.hex_21.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartCovarianceHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Matrix
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.ChartCovPf
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.ChartCovPf.bqL_apply (H M N : B.Mat k r) : bqL H M N = Mᴴ * H * N := by sorry
