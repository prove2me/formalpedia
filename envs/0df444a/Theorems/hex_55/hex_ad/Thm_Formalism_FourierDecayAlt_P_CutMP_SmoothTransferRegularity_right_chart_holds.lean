-- Prove2me | Theorems.hex_55.hex_ad.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_right_chart_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.right_chart_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:29:53.367493+00:00
-- url     : https://prove2.me/theorems/55addea4-2b29-5e26-89cc-1a8a80f0d2ad
-- title:
--   Smooth Transfer Regularity: right chart holds
-- statement:
--   The Smooth Transfer Regularity construction uses the right chart holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RightChartHolds.lean#L91-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RightChartHolds.lean#L91-L149

import Definitions.hex_38.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartEqsOfParts
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_1c.hex_be.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RightChartHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Matrix Filter
open scoped ContDiff Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
attribute [local instance] Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.rwcN
attribute [local instance] Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.rwcS
open RightChartMultiplication

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.right_chart_holds : RwChart := by sorry
