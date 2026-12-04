-- Prove2me | Theorems.hex_4d.hex_7e.Thm_Formalism_FourierDecayAlt_P_JCx4_mb_sum_mono
-- name    : Formalism.FourierDecayAlt.P.JCx4.mb_sum_mono
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:46:18.696535+00:00
-- url     : https://prove2.me/theorems/4d7e7750-8195-5ef5-bc24-659695084197
-- title:
--   JCx4: mb sum mono
-- statement:
--   The JCx4 construction uses the mb sum mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositiveDensityModerateGrowth.lean#L558-L560
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositiveDensityModerateGrowth.lean#L558-L560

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

theorem Formalism.FourierDecayAlt.P.JCx4.mb_sum_mono (F : mbV k r → E) (g : mbV k r) {a b : ℕ} (h : a ≤ b) :
    ∑ l ∈ Finset.range a, ‖iteratedFDeriv ℝ l F g‖ ≤ ∑ l ∈ Finset.range b, ‖iteratedFDeriv ℝ l F g‖ := by sorry
