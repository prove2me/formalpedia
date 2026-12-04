-- Prove2me | Theorems.hex_cd.hex_31.Thm_Formalism_FourierDecayAlt_P_JCx4_mb_L_iter
-- name    : Formalism.FourierDecayAlt.P.JCx4.mb_L_iter
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:46:04.819162+00:00
-- url     : https://prove2.me/theorems/cd316e8e-b30c-5e08-bb4b-d0c415224292
-- title:
--   JCx4: mb L iter
-- statement:
--   The JCx4 construction uses the mb L iter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositiveDensityModerateGrowth.lean#L478-L500
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositiveDensityModerateGrowth.lean#L478-L500

import Definitions.hex_56.hex_52.Def_Formalism_HermitianCurvature_StatementJC
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCx4
open Formalism.FourierDecayAlt.P.BetaSesquilinearity
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.JCx4.mb_L_iter (x : Bool × Mat k r) (hx : ‖x.2‖ ≤ 1) (j : ℕ) (g : mbV k r) :
    ‖iteratedFDeriv ℝ j (mb_L x) g‖ ≤ ((2 * r + k + 1 : ℕ) : ℝ) * (1 + ‖g‖) := by sorry
