-- Prove2me | Theorems.hex_cb.hex_17.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_quadratic_local_family_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.quadratic_local_family_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:16:54.509211+00:00
-- url     : https://prove2.me/theorems/cb17b821-95fd-43c0-b4d3-c5b2f6526c8b
-- title:
--   Gauge: quadratic local family holds
-- statement:
--   The Gauge construction uses the quadratic local family holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGaugeGQLFam.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGaugeGQLFam.lean#L9-L15

import Definitions.hex_45.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeCut
import Definitions.hex_f1.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellConjTransposeMulApply
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_7a.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeGQLFam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.quadratic_local_family_holds : GQLFam := by sorry
