-- Prove2me | Theorems.hex_91.hex_35.Thm_Formalism_FourierDecayAlt_P_PBF_qC_ofReal
-- name    : Formalism.FourierDecayAlt.P.PBF.qC_ofReal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T07:39:47.602999+00:00
-- url     : https://prove2.me/theorems/9135d5d5-7511-4716-97c0-ec9a5707c707
-- title:
--   PBF: q C of Real
-- statement:
--   The PBF construction uses the q C of Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L54-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L54-L58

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

theorem Formalism.FourierDecayAlt.P.PBF.qC_ofReal (y : ℝ) :
    M.qC P (y : ℂ) = ((-(P.T * P.T') * ∏ i ∈ Icc 1 P.k, ((y + 1 / 2 + P.u i) * (y + 1 / 2 + P.u' i)) : ℝ) : ℂ) := by sorry
