-- Prove2me | Theorems.hex_a3.hex_c6.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_elliptic_regularity_transfer_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.elliptic_regularity_transfer_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:09:24.380292+00:00
-- url     : https://prove2.me/theorems/a3c6f49e-eb79-54ca-94aa-89f28f1abd1c
-- title:
--   Smooth Transfer Regularity: elliptic regularity transfer holds
-- statement:
--   The Smooth Transfer Regularity construction uses the elliptic regularity transfer holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEllRegBridge.lean#L61-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEllRegBridge.lean#L61-L105

import Definitions.hex_af.hex_22.Def_Formalism_UnipotentAdelicQuotients_EllReg
import Definitions.hex_ff.hex_ae.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferSmoothOfRegularity
import Definitions.hex_bb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEllRegBridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
open MeasureTheory
open scoped ContDiff

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.elliptic_regularity_transfer_holds : EllRegBridge := by sorry
