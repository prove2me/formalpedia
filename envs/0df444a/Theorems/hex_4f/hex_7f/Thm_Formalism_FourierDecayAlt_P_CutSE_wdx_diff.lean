-- Prove2me | Theorems.hex_4f.hex_7f.Thm_Formalism_FourierDecayAlt_P_CutSE_wdx_diff
-- name    : Formalism.FourierDecayAlt.P.CutSE.wdx_diff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:20:35.858678+00:00
-- url     : https://prove2.me/theorems/4f7fb1fd-fdc5-56b0-a87d-c5d9672cda28
-- title:
--   Cut SE: wdx diff
-- statement:
--   The Cut SE construction uses the wdx diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEWdExpand.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEWdExpand.lean#L9-L16

import Definitions.hex_09.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE2
import Definitions.hex_80.hex_63.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEWdExpand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE

theorem Formalism.FourierDecayAlt.P.CutSE.wdx_diff {n m : ℕ} {f : ℂ → ℂ} (hf : ContDiffOn ℝ n f {t | t ≠ 0}) (hm : m < n) {t : ℂ} (ht : t ≠ 0) :
    DifferentiableAt ℝ (iteratedFDeriv ℝ m f) t := by sorry
