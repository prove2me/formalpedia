-- Prove2me | Theorems.hex_60.hex_85.Thm_Formalism_FourierDecayAlt_P_JCx4_mb_bridge
-- name    : Formalism.FourierDecayAlt.P.JCx4.mb_bridge
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:46:18.185289+00:00
-- url     : https://prove2.me/theorems/6085025a-f1a4-5c8b-bde5-0644d164c46d
-- title:
--   JCx4: mb bridge
-- statement:
--   The JCx4 construction uses the mb bridge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositiveDensityModerateGrowth.lean#L651-L673
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositiveDensityModerateGrowth.lean#L651-L673

import Definitions.hex_56.hex_52.Def_Formalism_HermitianCurvature_StatementJC
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm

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

theorem Formalism.FourierDecayAlt.P.JCx4.mb_bridge (f : Mat k r → E) (w : List (Bool × Mat k r)) (j : ℕ)
    (hf : ContDiff ℝ (((w.length + j : ℕ) : ℕ∞) : WithTop ℕ∞) (fun v : mbV k r => f (mb_e k r v))) :
    ∀ g : Mat k r, Dw w f g = mb_DwV w (fun v : mbV k r => f (mb_e k r v)) ((mb_e k r).symm g) := by sorry
