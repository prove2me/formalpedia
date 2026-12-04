-- Prove2me | Theorems.hex_94.hex_96.Thm_Formalism_FourierDecayAlt_P_JCx4_Dx_comp_mb_e_symm
-- name    : Formalism.FourierDecayAlt.P.JCx4.Dx_comp_mb_e_symm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T16:46:16.379291+00:00
-- url     : https://prove2.me/theorems/94962272-308e-5472-bb87-520ffb5a51a0
-- title:
--   JCx4: Dx comp mb e symm
-- statement:
--   The JCx4 construction uses the Dx comp mb e symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositiveDensityModerateGrowth.lean#L635-L649
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PositiveDensityModerateGrowth.lean#L635-L649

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

theorem Formalism.FourierDecayAlt.P.JCx4.Dx_comp_mb_e_symm (x : Bool × Mat k r) {G : mbV k r → E} (hG : Differentiable ℝ G) (g : Mat k r) :
    Dx x (fun M : Mat k r => G ((mb_e k r).symm M)) g = mb_DxV x G ((mb_e k r).symm g) := by sorry
