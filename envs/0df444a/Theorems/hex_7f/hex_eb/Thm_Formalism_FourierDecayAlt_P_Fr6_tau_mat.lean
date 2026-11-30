-- Prove2me | Theorems.hex_7f.hex_eb.Thm_Formalism_FourierDecayAlt_P_Fr6_tau_mat
-- name    : Formalism.FourierDecayAlt.P.Fr6.tau_mat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T03:33:13.519027+00:00
-- url     : https://prove2.me/theorems/7feb6ebb-19a7-4495-a5e1-c3d35da4f7d3
-- title:
--   Fr6: tau mat
-- statement:
--   The Fr6 construction uses the tau mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/EmbedLoweringConstant.lean#L39-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/EmbedLoweringConstant.lean#L39-L51

import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_54.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferMatrixFactorization
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a2.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbedLoweringConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.YangianSpanCharacter.T Formalism.YangianSpanCharacter.Y Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Fr6
set_option linter.unusedSimpArgs false
variable {B : Type} [Ring B] [Algebra ℂ B]

theorem Formalism.FourierDecayAlt.P.Fr6.tau_mat (D : ℂ) (hD1 : D - 1 ≠ 0) (zi zbi G la F τ s T : B)
    (hτ : F * τ = T * F) (hTzi : T * zi = zi * T) (hTw : T * (zbi * G) = zbi * G * T)
    (hcore : D • (T * la * F - la * T * F) = T * la * F - F * s) :
    (!![zi, 0; 0, zbi] * !![1, 0; G * la, G]) *
        (!![F, 0; 0, F] * ((D - 1)⁻¹ • !![D • τ, 0; -s, (D - 1) • τ])) =
      !![T, 0; 0, T] * (!![(D / (D - 1)) • 1, 0; 0, 1] *
        ((!![zi, 0; 0, zbi] * !![1, 0; G * la, G]) * !![F, 0; 0, F])) := by sorry
