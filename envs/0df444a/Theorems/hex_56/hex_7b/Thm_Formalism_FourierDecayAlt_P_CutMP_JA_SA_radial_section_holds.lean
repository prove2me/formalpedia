-- Prove2me | Theorems.hex_56.hex_7b.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_radial_section_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SA.radial_section_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:49:26.949488+00:00
-- url     : https://prove2.me/theorems/567b8fe7-4707-5b6e-84f6-9ca29da60e84
-- title:
--   SA: radial section holds
-- statement:
--   The SA construction uses the radial section holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASASecRad.lean#L14-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASASecRad.lean#L14-L65

import Definitions.hex_ca.hex_e1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASASectionCut
import Definitions.hex_94.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTSSTr
import Definitions.hex_3d.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEnTrSmooth
import Definitions.hex_d1.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASASecRad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SA
open Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.SSTr
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SA.radial_section_holds : SARadSec := by sorry
