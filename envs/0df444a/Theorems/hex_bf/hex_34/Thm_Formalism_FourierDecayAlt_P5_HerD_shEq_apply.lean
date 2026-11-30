-- Prove2me | Theorems.hex_bf.hex_34.Thm_Formalism_FourierDecayAlt_P5_HerD_shEq_apply
-- name    : Formalism.FourierDecayAlt.P5.HerD.shEq_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:58:04.252278+00:00
-- url     : https://prove2.me/theorems/bf34a59a-94c1-5be8-a125-dfaf86fd2f34
-- title:
--   Her D: sh Eq apply
-- statement:
--   The Her D construction uses the sh Eq apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelSquareIntegrableOfTransport.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelSquareIntegrableOfTransport.lean#L32-L36

import Definitions.hex_c6.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianSquareIntegrableAll
import Definitions.hex_57.hex_64.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevTransportHer
import Definitions.hex_1d.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelSquareIntegrableOfTransport
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerD
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC

theorem Formalism.FourierDecayAlt.P5.HerD.shEq_apply {r : ℕ} (i : Fin (r + 1)) (c' : Cf (r - i) 0) (l : {l : Fin r // i.val ≤ l.val}) :
    shEq i c' l = c' ((shIdx i).symm l) := by sorry
