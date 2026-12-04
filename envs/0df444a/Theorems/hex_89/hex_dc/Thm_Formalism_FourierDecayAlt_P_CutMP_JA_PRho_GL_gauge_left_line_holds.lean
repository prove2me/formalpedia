-- Prove2me | Theorems.hex_89.hex_dc.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_PRho_GL_gauge_left_line_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.PRho.GL.gauge_left_line_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:37:16.955488+00:00
-- url     : https://prove2.me/theorems/89dc114a-ffe7-5635-b7c8-08baa0e45b83
-- title:
--   GL: gauge left line holds
-- statement:
--   The GL construction uses the gauge left line holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAGaugeLinesLeft.lean#L13-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAGaugeLinesLeft.lean#L13-L77

import Definitions.hex_57.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGaugeLinesCut
import Definitions.hex_b3.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnRepDatumUnit
import Definitions.hex_77.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLAtMost
import Definitions.hex_27.hex_6f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAGaugeLinesLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.PRho Formalism.FourierDecayAlt.P.CutMP.JA.PRho.GL
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep

theorem Formalism.FourierDecayAlt.P.CutMP.JA.PRho.GL.gauge_left_line_holds : GLLeft := by sorry
