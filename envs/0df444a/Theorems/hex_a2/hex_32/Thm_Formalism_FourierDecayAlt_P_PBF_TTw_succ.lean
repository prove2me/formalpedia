-- Prove2me | Theorems.hex_a2.hex_32.Thm_Formalism_FourierDecayAlt_P_PBF_TTw_succ
-- name    : Formalism.FourierDecayAlt.P.PBF.TTw_succ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:32:44.152371+00:00
-- url     : https://prove2.me/theorems/a2320eb2-695a-5fbc-a8df-eb3fcd25a24e
-- title:
--   PBF: TTw succ
-- statement:
--   The PBF construction uses the TTw succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L290-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L290-L298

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
variable {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ}

theorem Formalism.FourierDecayAlt.P.PBF.TTw_succ (QQ : ℂ → M2 A) (u : List (Letter ℂ (Fin n))) (Y : ℂ) :
    TTw QQ (u.map upL) Y = (TTw QQ u Y).map liftM := by sorry
