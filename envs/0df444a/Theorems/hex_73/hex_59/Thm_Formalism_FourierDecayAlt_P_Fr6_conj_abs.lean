-- Prove2me | Theorems.hex_73.hex_59.Thm_Formalism_FourierDecayAlt_P_Fr6_conj_abs
-- name    : Formalism.FourierDecayAlt.P.Fr6.conj_abs
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T03:32:35.15212+00:00
-- url     : https://prove2.me/theorems/7359d3fa-ec4e-5143-967b-45388dde2992
-- title:
--   Fr6: conj abs
-- statement:
--   The Fr6 construction uses the conj abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/EmbedLoweringConstant.lean#L87-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/EmbedLoweringConstant.lean#L87-L96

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

theorem Formalism.FourierDecayAlt.P.Fr6.conj_abs (G Gi xa xai κ κi l0 β e dd : B)
    (c2 : (l0 + κ * e) * (G * xa) = G * xa * ((l0 + κ * e) + (-β + κ * dd)))
    (hlG : l0 * G = G * (l0 - β)) (hκG : κ * G = G * κ) (heG : e * G = G * e) (hGi : Gi * G = 1)
    (hlx : l0 * xa = xa * l0) (hβx : β * xa = xa * β) (hκx : κ * xa = xa * κ) (hκi : κi * κ = 1)
    (hxi : xai * xa = 1) : xai * e * xa = e + dd := by sorry
