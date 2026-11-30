-- Prove2me | Theorems.hex_c4.hex_a1.Thm_Formalism_FourierDecayAlt_P_PBF_cutWord_mem
-- name    : Formalism.FourierDecayAlt.P.PBF.cutWord_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T07:33:29.490687+00:00
-- url     : https://prove2.me/theorems/c4a1119e-c653-49d4-9935-e13a8c454205
-- title:
--   PBF: cut Word mem
-- statement:
--   The PBF construction uses the cut Word mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L112-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L112-L115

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

theorem Formalism.FourierDecayAlt.P.PBF.cutWord_mem {l0 : ℕ} {v : List C.Letter} (h : KB.CutWord P l0 v) {a : C.Letter} (ha : a ∈ v) :
    I.OnCut P.u P.u' l0 a.2 := by sorry
