-- Prove2me | Theorems.hex_60.hex_4f.Thm_Formalism_FourierDecayAlt_P_PBF_positioned_cons
-- name    : Formalism.FourierDecayAlt.P.PBF.positioned_cons
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T07:42:37.26799+00:00
-- url     : https://prove2.me/theorems/604f7c50-5078-429d-94a8-d1b59aa9e74e
-- title:
--   PBF: positioned cons
-- statement:
--   The PBF construction uses the positioned cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L443-L446
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L443-L446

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

theorem Formalism.FourierDecayAlt.P.PBF.positioned_cons (l : C.Letter) (w : List C.Letter) :
    D.positionted (l :: w) = (⟨l.1, 0, (l.2 : ℂ)⟩ : Letter ℂ (Fin (w.length + 1))) :: (D.positionted w).map upL := by sorry
