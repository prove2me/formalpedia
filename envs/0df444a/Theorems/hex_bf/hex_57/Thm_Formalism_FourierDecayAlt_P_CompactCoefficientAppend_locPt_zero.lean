-- Prove2me | Theorems.hex_bf.hex_57.Thm_Formalism_FourierDecayAlt_P_CompactCoefficientAppend_locPt_zero
-- name    : Formalism.FourierDecayAlt.P.CompactCoefficientAppend.locPt_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:41:05.636052+00:00
-- url     : https://prove2.me/theorems/bf57ec35-521a-5ea5-86e8-477c9dcfc87d
-- title:
--   Compact Coefficient Append: loc Pt zero
-- statement:
--   The Compact Coefficient Append construction uses the loc Pt zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TopUnipotentIntegralRankZero.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/TopUnipotentIntegralRankZero.lean#L9-L16

import Definitions.hex_db.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CptCoefContSupp
import Definitions.hex_cb.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopUnipotentIntegralRankZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CompactCoefficientAppend

theorem Formalism.FourierDecayAlt.P.CompactCoefficientAppend.locPt_zero {h : C.LPt} {n : ℕ} (hh : D.IsLocPt h n) (hn : n = 0) : h = [] := by sorry
