-- Prove2me | Theorems.hex_70.hex_c6.Thm_Formalism_FourierDecayAlt_P_CutBP_TDM_measurable_wPt_bigPt
-- name    : Formalism.FourierDecayAlt.P.CutBP.TDM.measurable_wPt_bigPt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:47:05.640482+00:00
-- url     : https://prove2.me/theorems/70c60e16-697f-5689-9114-6f5b568d9327
-- title:
--   TDM: measurable w Pt big Pt
-- statement:
--   The TDM construction uses the measurable w Pt big Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFTopFormTDMSE.lean#L37-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFTopFormTDMSE.lean#L37-L44

import Definitions.hex_e9.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopFormTDM
import Definitions.hex_72.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopFormTDMSE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.TDM
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutBP.TDM.measurable_wPt_bigPt (TT : ℝ) (r : ℕ) :
    Measurable (fun c : Fin (r + 1) → ℂ => Top.wPt TT r (TBB.bigPt r c)) := by sorry
