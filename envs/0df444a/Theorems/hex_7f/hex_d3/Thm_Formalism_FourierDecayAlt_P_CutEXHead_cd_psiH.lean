-- Prove2me | Theorems.hex_7f.hex_d3.Thm_Formalism_FourierDecayAlt_P_CutEXHead_cd_psiH
-- name    : Formalism.FourierDecayAlt.P.CutEXHead.cd_psiH
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:09:47.330489+00:00
-- url     : https://prove2.me/theorems/7fd3ae58-a115-59d6-9e14-41907b37362e
-- title:
--   Cut EXHead: cd psi H
-- statement:
--   The Cut EXHead construction uses the cd psi H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXHeadFam.lean#L35-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutEXHeadFam.lean#L35-L43

import Definitions.hex_ed.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX2
import Definitions.hex_3b.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHBPts
import Definitions.hex_09.hex_5f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockTwoDiagonalZeroSize
import Definitions.hex_3a.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AestronglyMeasurableGermIntegrand
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_c2.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXHeadFam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutEXHead

theorem Formalism.FourierDecayAlt.P.CutEXHead.cd_psiH (h : C.LPt) :
    ContDiff ℝ ∞ (fun v : PBQ.XH h => G.psi U.betaU (U.subS (LeftFubiniLemmas.lhOf (D.ptPerm h) v))) := by sorry
