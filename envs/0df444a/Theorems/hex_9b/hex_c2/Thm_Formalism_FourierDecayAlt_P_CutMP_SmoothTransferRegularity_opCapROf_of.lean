-- Prove2me | Theorems.hex_9b.hex_c2.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_opCapROf_of
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.opCapROf_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:16:54.501005+00:00
-- url     : https://prove2.me/theorems/9bc2bebc-ac68-5dc7-9154-987fd625958b
-- title:
--   Smooth Transfer Regularity: op Cap ROf of
-- statement:
--   The Smooth Transfer Regularity construction uses the op Cap ROf of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OpCapLOfOf.lean#L73-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/OpCapLOfOf.lean#L73-L97

import Definitions.hex_8e.hex_a4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartSysWOfPartsOf
import Definitions.hex_c4.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpCapLOfOf
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT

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

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.opCapROf_of (hA : WFamApp) (hS : WFamSymb) (hT : TrRealLie) (hK : CkLevOn) : OpCapROf := by sorry
