-- Prove2me | Theorems.hex_b9.hex_22.Thm_Formalism_FourierDecayAlt_P_CutSE_spectral_sobolev_second_order
-- name    : Formalism.FourierDecayAlt.P.CutSE.spectral_sobolev_second_order
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:05:16.968033+00:00
-- url     : https://prove2.me/theorems/b9226e1f-39ee-5f58-b9b2-a7e1d26d2cb8
-- title:
--   Cut SE: spectral sobolev second order
-- statement:
--   The Cut SE construction uses the spectral sobolev second order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SpectralSobolevSecondOrder.lean#L124-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SpectralSobolevSecondOrder.lean#L124-L281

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

theorem Formalism.FourierDecayAlt.P.CutSE.spectral_sobolev_second_order : JSSob2 := by sorry
