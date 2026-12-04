-- Prove2me | Theorems.hex_8c.hex_3e.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_chart_covariance_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.chart_covariance_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:16:29.992572+00:00
-- url     : https://prove2.me/theorems/8c3e9dc3-2c81-5099-9308-d50d24f7ccaa
-- title:
--   Smooth Transfer Regularity: chart covariance holds
-- statement:
--   The Smooth Transfer Regularity construction uses the chart covariance holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ChartCovarianceHolds.lean#L170-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ChartCovarianceHolds.lean#L170-L180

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
open ChartCovPf

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.chart_covariance_holds : ChartCov := by sorry
