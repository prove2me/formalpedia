-- Prove2me | Theorems.hex_51.hex_75.Thm_Formalism_FourierDecayAlt_P_CutBP_TDM_measurable_nPt_bigPt
-- name    : Formalism.FourierDecayAlt.P.CutBP.TDM.measurable_nPt_bigPt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:47:40.547011+00:00
-- url     : https://prove2.me/theorems/51756395-4ebf-5473-99b3-4cf81138f293
-- title:
--   TDM: measurable n Pt big Pt
-- statement:
--   The TDM construction uses the measurable n Pt big Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFTopFormTDMSE.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNFTopFormTDMSE.lean#L17-L26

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

theorem Formalism.FourierDecayAlt.P.CutBP.TDM.measurable_nPt_bigPt (k r : ℕ) (TT : ℝ) :
    Measurable (fun c : Fin (r + 1) → ℂ => TBB.nPt k r TT (TBB.bigPt r c)) := by sorry
