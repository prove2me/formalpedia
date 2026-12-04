-- Prove2me | Theorems.hex_ba.hex_96.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_chartSysWOfParts_of
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.chartSysWOfParts_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:56:09.410259+00:00
-- url     : https://prove2.me/theorems/ba963de2-c623-5b0e-b84e-a4028bed77fd
-- title:
--   Smooth Transfer Regularity: chart Sys WOf Parts of
-- statement:
--   The Smooth Transfer Regularity construction uses the chart Sys WOf Parts of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ChartSysWOfPartsOf.lean#L110-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ChartSysWOfPartsOf.lean#L110-L217

import Definitions.hex_38.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartEqsOfParts
import Definitions.hex_8e.hex_a4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartSysWOfPartsOf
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

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.chartSysWOfParts_of (hCV : OpCVOf) (hCR : OpCapROf) (hCL : OpCapLOf) (hNil : NilOfCharpoly)
    (hConj : ConjAlg) (hCovL : CovL) : ChartSysWOfParts := by sorry
