-- Prove2me | Theorems.hex_72.hex_d9.Thm_Formalism_FourierDecayAlt_P_PBF_Lw_pairwise
-- name    : Formalism.FourierDecayAlt.P.PBF.Lw_pairwise
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T08:01:26.937512+00:00
-- url     : https://prove2.me/theorems/72d9a8b7-96c3-4be7-a167-ec9b0dbe723a
-- title:
--   PBF: Lw pairwise
-- statement:
--   The PBF construction uses the Lw pairwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L600-L613
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L600-L613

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
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem Formalism.FourierDecayAlt.P.PBF.Lw_pairwise (w : List C.Letter) (ys : List ℝ) (h : ys.Pairwise fun y y' => 2 < |y - y'|) :
    (Lw ys w).Pairwise fun l l' => l.pt - l'.pt ≠ 0 ∧ l.pt - l'.pt ≠ 1 ∧ l.pt - l'.pt ≠ -1 := by sorry
