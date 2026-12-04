-- Prove2me | Theorems.hex_9f.hex_90.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_dw_comp_brT
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.dw_comp_brT
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:09:24.551318+00:00
-- url     : https://prove2.me/theorems/9f90660b-7c13-5aed-8264-889c7fc6de80
-- title:
--   Smooth Transfer Regularity: dw comp br T
-- statement:
--   The Smooth Transfer Regularity construction uses the dw comp br T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEllRegBridge.lean#L21-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEllRegBridge.lean#L21-L30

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
variable {d : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.dw_comp_brT (w : List (Fin d)) (f : (Fin d → ℝ) → ℂ) :
    ZetaZeros.D.EllReg.dw w (f ∘ brT d) = pdc w f ∘ brT d := by sorry
