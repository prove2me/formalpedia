-- Prove2me | Theorems.hex_c6.hex_e8.Thm_Formalism_FourierDecayAlt_P_CutSE_path_cont_im
-- name    : Formalism.FourierDecayAlt.P.CutSE.path_cont_im
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:01:16.313586+00:00
-- url     : https://prove2.me/theorems/c6e898bf-60d0-57c5-b56b-76b2b83f7669
-- title:
--   Cut SE: path cont im
-- statement:
--   The Cut SE construction uses the path cont im property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SpectralSobolevSecondOrder.lean#L100-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SpectralSobolevSecondOrder.lean#L100-L101

import Definitions.hex_df.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceCut
import Definitions.hex_25.hex_03.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SpectralSobolevSecondOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Set
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE

theorem Formalism.FourierDecayAlt.P.CutSE.path_cont_im (x : ℝ) : Continuous (fun w : ℝ => (x : ℂ) + (w : ℂ) * Complex.I) := by sorry
