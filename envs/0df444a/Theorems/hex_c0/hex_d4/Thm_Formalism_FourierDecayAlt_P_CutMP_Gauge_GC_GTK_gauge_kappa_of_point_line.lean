-- Prove2me | Theorems.hex_c0.hex_d4.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_GTK_gauge_kappa_of_point_line
-- name    : Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.GTK.gauge_kappa_of_point_line
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:56:57.659954+00:00
-- url     : https://prove2.me/theorems/c0d4f705-286c-559d-aa65-44c0ace229e0
-- title:
--   GTK: gauge kappa of point line
-- statement:
--   The GTK construction uses the gauge kappa of point line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGenTransferKAsm.lean#L52-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGenTransferKAsm.lean#L52-L162

import Definitions.hex_da.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_GCore_GenTransferKapCut
import Definitions.hex_eb.hex_f2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeVLem
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Definitions.hex_d8.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedF
import Definitions.hex_98.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGenTransferKAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.GTK
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.Gauge

theorem Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.GTK.gauge_kappa_of_point_line : GTKapOfCut := by sorry
