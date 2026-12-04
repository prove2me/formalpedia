-- Prove2me | Theorems.hex_9e.hex_73.Thm_Formalism_FourierDecayAlt_P_JCx4_mb_DwV_contDiff
-- name    : Formalism.FourierDecayAlt.P.JCx4.mb_DwV_contDiff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:45:38.41115+00:00
-- url     : https://prove2.me/theorems/9e7385bd-78a3-5c74-99f4-4b7de22e6ae6
-- title:
--   JCx4: mb Dw V cont Diff
-- statement:
--   The JCx4 construction uses the mb Dw V cont Diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositiveDensityModerateGrowth.lean#L514-L522
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositiveDensityModerateGrowth.lean#L514-L522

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

theorem Formalism.FourierDecayAlt.P.JCx4.mb_DwV_contDiff (w : List (Bool × Mat k r)) (j : ℕ) {F : mbV k r → E}
    (hF : ContDiff ℝ (((w.length + j : ℕ) : ℕ∞) : WithTop ℕ∞) F) :
    ContDiff ℝ ((j : ℕ∞) : WithTop ℕ∞) (mb_DwV w F) := by sorry
