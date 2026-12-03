-- Prove2me | Theorems.hex_8f.hex_77.Thm_Formalism_FourierDecayAlt_P_PBF_cutWord_pairwise
-- name    : Formalism.FourierDecayAlt.P.PBF.cutWord_pairwise
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T06:49:34.891467+00:00
-- url     : https://prove2.me/theorems/8f772d7d-9eec-5dd2-9622-205bb89344d2
-- title:
--   PBF: cut Word pairwise
-- statement:
--   The PBF construction uses the cut Word pairwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L106-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L106-L110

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

theorem Formalism.FourierDecayAlt.P.PBF.cutWord_pairwise {l0 : ℕ} {v : List C.Letter} (h : KB.CutWord P l0 v) :
    v.Pairwise (fun a b => 2 < |a.2 - b.2|) := by sorry
