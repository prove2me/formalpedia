-- Prove2me | Theorems.hex_aa.hex_01.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_RightChartMultiplication_lcurve_hasDerivAt
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.RightChartMultiplication.lcurve_hasDerivAt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:32:02.08391+00:00
-- url     : https://prove2.me/theorems/aa012179-40b6-5def-a0e8-bef970c916c8
-- title:
--   Right Chart Multiplication: lcurve has Deriv At
-- statement:
--   The Right Chart Multiplication construction uses the lcurve has Deriv At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RightChartHolds.lean#L51-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RightChartHolds.lean#L51-L57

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
open Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.RightChartMultiplication
variable {d : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.RightChartMultiplication.lcurve_hasDerivAt {k r : ℕ} (X g : B.Mat k r) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp ((t : ℂ) • X) * g) (X * g) 0 := by sorry
