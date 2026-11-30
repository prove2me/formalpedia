-- Prove2me | Theorems.hex_87.hex_e5.Thm_Formalism_FourierDecayAlt_P_PBF_Ww_cons
-- name    : Formalism.FourierDecayAlt.P.PBF.Ww_cons
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:36:21.308832+00:00
-- url     : https://prove2.me/theorems/87e513af-3d11-598d-848d-effb7437c06c
-- title:
--   PBF: Ww cons
-- statement:
--   The PBF construction uses the Ww cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L466-L468
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L466-L468

import Definitions.hex_5c.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PrStarFst
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_f4.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsertUnitMatrixZeroApply
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map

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

theorem Formalism.FourierDecayAlt.P.PBF.Ww_cons (y : ℝ) (ys : List ℝ) (w : List C.Letter) : Ww (y :: ys) w = (Ww ys w).map upL := by sorry
