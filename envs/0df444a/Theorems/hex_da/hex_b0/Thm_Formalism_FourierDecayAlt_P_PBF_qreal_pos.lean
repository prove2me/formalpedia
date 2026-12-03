-- Prove2me | Theorems.hex_da.hex_b0.Thm_Formalism_FourierDecayAlt_P_PBF_qreal_pos
-- name    : Formalism.FourierDecayAlt.P.PBF.qreal_pos
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:36:35.675536+00:00
-- url     : https://prove2.me/theorems/dab0d175-ed91-569c-b22d-2201467eda09
-- title:
--   PBF: qreal pos
-- statement:
--   The PBF construction uses the qreal pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L31-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L31-L52

import Definitions.hex_5c.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PrStarFst
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_f4.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsertUnitMatrixZeroApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open Finset Formalism.FourierDecayAlt.Wd
variable (P : M.Par)

theorem Formalism.FourierDecayAlt.P.PBF.qreal_pos (hOK : P.OK) (l : ℕ) (hl1 : 1 ≤ l) (hlk : l ≤ P.k) (y : ℝ) (hy : I.OnCut P.u P.u' l y) :
    0 < -(P.T * P.T') * ∏ i ∈ Icc 1 P.k, ((y + 1 / 2 + P.u i) * (y + 1 / 2 + P.u' i)) := by sorry
