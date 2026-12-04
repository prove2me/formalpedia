-- Prove2me | Theorems.hex_d5.hex_ed.Thm_Formalism_FourierDecayAlt_P_CutSE_path_cont_re
-- name    : Formalism.FourierDecayAlt.P.CutSE.path_cont_re
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:01:11.233929+00:00
-- url     : https://prove2.me/theorems/d5ed26c0-55fd-5398-9f45-8050a1ba1d1a
-- title:
--   Cut SE: path cont re
-- statement:
--   The Cut SE construction uses the path cont re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SpectralSobolevSecondOrder.lean#L97-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SpectralSobolevSecondOrder.lean#L97-L98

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

theorem Formalism.FourierDecayAlt.P.CutSE.path_cont_re (v : ℝ) : Continuous (fun w : ℝ => (w : ℂ) + (v : ℂ) * Complex.I) := by sorry
