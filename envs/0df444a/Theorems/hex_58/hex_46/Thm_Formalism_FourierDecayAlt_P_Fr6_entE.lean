-- Prove2me | Theorems.hex_58.hex_46.Thm_Formalism_FourierDecayAlt_P_Fr6_entE
-- name    : Formalism.FourierDecayAlt.P.Fr6.entE
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T03:32:42.458349+00:00
-- url     : https://prove2.me/theorems/584612d7-755b-4c85-a676-9d54a07836c2
-- title:
--   Fr6: ent E
-- statement:
--   The Fr6 construction uses the ent E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/EmbedLoweringConstant.lean#L113-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/EmbedLoweringConstant.lean#L113-L121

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

theorem Formalism.FourierDecayAlt.P.Fr6.entE (D : ℂ) (w β κ lam l0 ea e dd xa xai l η : B)
    (hl0 : l0 = lam - D • β) (he : e = ea + D • dd) (hl : l = l0 + κ * e) (hη : η = -β + κ * dd)
    (hconj : xai * e * xa = e + dd)
    (hlw : lam * w = w * (lam - β)) (hβw : β * w = w * β)
    (hκw' : κ * w = w * κ) (heaw : ea * w = w * ea) (hddw : dd * w = w * dd) :
    (l0 + κ * (xai * e * xa)) * w = w * (l + η) := by sorry
