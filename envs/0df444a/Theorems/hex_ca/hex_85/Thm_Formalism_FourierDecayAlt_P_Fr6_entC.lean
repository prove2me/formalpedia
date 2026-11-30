-- Prove2me | Theorems.hex_ca.hex_85.Thm_Formalism_FourierDecayAlt_P_Fr6_entC
-- name    : Formalism.FourierDecayAlt.P.Fr6.entC
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T03:32:56.492207+00:00
-- url     : https://prove2.me/theorems/ca8517fb-9729-4b19-b77f-d302d2c177de
-- title:
--   Fr6: ent C
-- statement:
--   The Fr6 construction uses the ent C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/EmbedLoweringConstant.lean#L123-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/EmbedLoweringConstant.lean#L123-L127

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

theorem Formalism.FourierDecayAlt.P.Fr6.entC (D : ℂ) (hD1 : D - 1 ≠ 0) (w la l η T liftZP_unit : B) (hlη : l = la + D • η)
    (c1 : la * T = T * (la + η)) (hTw : T * w = w * T) (hE : liftZP_unit * w = w * (l + η)) :
    (D - 1)⁻¹ • (-(w * la * T) + D • (w * T * l)) = T * (liftZP_unit * w) := by sorry
