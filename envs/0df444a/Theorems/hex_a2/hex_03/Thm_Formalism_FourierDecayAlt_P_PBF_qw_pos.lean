-- Prove2me | Theorems.hex_a2.hex_03.Thm_Formalism_FourierDecayAlt_P_PBF_qw_pos
-- name    : Formalism.FourierDecayAlt.P.PBF.qw_pos
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T08:06:56.491365+00:00
-- url     : https://prove2.me/theorems/a20316be-4452-4ca1-ac02-347f0f22041e
-- title:
--   PBF: qw pos
-- statement:
--   The PBF construction uses the qw pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L117-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InsertUnitMatrixZeroApply.lean#L117-L136

import Definitions.hex_5c.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PrStarFst
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_f4.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsertUnitMatrixZeroApply
import Theorems.hex_89.hex_dc.Thm_Formalism_FourierDecayAlt_P_Fr2_qw_pos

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

theorem Formalism.FourierDecayAlt.P.PBF.qw_pos (hOK : P.OK) (l0 : ℕ) (hl1 : 1 ≤ l0) (hlk : l0 ≤ P.k) (w : List C.Letter) (ys : List ℝ)
    (h1 : KB.CutWord P l0 (KB.plusW ys w)) (_h2 : KB.CutWord P l0 (KB.minusW ys w)) :
    ∀ y ∈ ys, 0 < (qw (M.qC P) (D.positionted w) (y : ℂ)).re ∧ (qw (M.qC P) (D.positionted w) (y : ℂ)).im = 0 := by sorry
