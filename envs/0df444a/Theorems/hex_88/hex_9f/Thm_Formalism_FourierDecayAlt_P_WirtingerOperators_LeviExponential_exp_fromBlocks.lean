-- Prove2me | Theorems.hex_88.hex_9f.Thm_Formalism_FourierDecayAlt_P_WirtingerOperators_LeviExponential_exp_fromBlocks
-- name    : Formalism.FourierDecayAlt.P.WirtingerOperators.LeviExponential.exp_fromBlocks
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:40:20.573228+00:00
-- url     : https://prove2.me/theorems/889f99c7-78e1-5f98-b4f5-0ffb3952ec40
-- title:
--   Levi Exponential: exp from Blocks
-- statement:
--   The Levi Exponential construction uses the exp from Blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ExpFromBlocks.lean#L30-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ExpFromBlocks.lean#L30-L43

import Definitions.hex_46.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParamCommF
import Definitions.hex_77.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpFromBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.WirtingerOperators Formalism.FourierDecayAlt.P.WirtingerOperators.LeviExponential
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
set_option backward.isDefEq.respectTransparency false

theorem Formalism.FourierDecayAlt.P.WirtingerOperators.LeviExponential.exp_fromBlocks (A : Matrix m m ℂ) (D : Matrix n n ℂ) :
    NormedSpace.exp (Matrix.fromBlocks A 0 0 D) = Matrix.fromBlocks (NormedSpace.exp A) 0 0 (NormedSpace.exp D) := by sorry
