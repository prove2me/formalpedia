-- Prove2me | Theorems.hex_93.hex_82.Thm_Formalism_FourierDecayAlt_P_JCx4_mb_letter
-- name    : Formalism.FourierDecayAlt.P.JCx4.mb_letter
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:46:19.902153+00:00
-- url     : https://prove2.me/theorems/93828a05-a903-58b8-9094-0ac05457d026
-- title:
--   JCx4: mb letter
-- statement:
--   The JCx4 construction uses the mb letter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositiveDensityModerateGrowth.lean#L524-L556
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositiveDensityModerateGrowth.lean#L524-L556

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

theorem Formalism.FourierDecayAlt.P.JCx4.mb_letter (x : Bool × Mat k r) (hx : ‖x.2‖ ≤ 1) (i : ℕ) {F : mbV k r → E}
    (hF : ContDiff ℝ (((i + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) F) (g : mbV k r) :
    ‖iteratedFDeriv ℝ i (mb_DxV x F) g‖ ≤
      (((i : ℝ) + 1) * 2 ^ i * ((2 * r + k + 1 : ℕ) : ℝ)) * (1 + ‖g‖) *
        ∑ l ∈ Finset.range (i + 2), ‖iteratedFDeriv ℝ l F g‖ := by sorry
