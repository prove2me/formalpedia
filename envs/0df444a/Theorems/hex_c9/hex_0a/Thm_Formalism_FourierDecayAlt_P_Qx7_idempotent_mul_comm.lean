-- Prove2me | Theorems.hex_c9.hex_0a.Thm_Formalism_FourierDecayAlt_P_Qx7_idempotent_mul_comm
-- name    : Formalism.FourierDecayAlt.P.Qx7.idempotent_mul_comm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:30:53.22805+00:00
-- url     : https://prove2.me/theorems/c90a2e9b-7e2f-4b8b-9d87-39465b92e94c
-- title:
--   Qx7: idempotent mul comm
-- statement:
--   The Qx7 construction uses the idempotent mul comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RttUpperRelationsFromDescent.lean#L34-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RttUpperRelationsFromDescent.lean#L34-L97

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_33.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmHalfIntegralGeneratorMemAlgebraicClosure
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_31.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RttUpperRelationsFromDescent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.YangianSpanCharacter.T
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx7
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {A : Type} [Ring A] [Algebra ℂ A]

theorem Formalism.FourierDecayAlt.P.Qx7.idempotent_mul_comm (r s t : Matrix (Fin 2) (Fin 2) A) (D : ℂ)
    (hst : ∀ a b c d, (1 : ℂ) • (s a b * t c d - t c d * s a b) = s c b * t a d - t c b * s a d)
    (hts : ∀ a b c d, (-1 : ℂ) • (t a b * s c d - s c d * t a b) = t c b * s a d - s c b * t a d)
    (hsr : ∀ a b c d, (1 - D) • (s a b * r c d - r c d * s a b) = s c b * r a d - r c b * s a d)
    (hrt : ∀ a b c d, D • (r a b * t c d - t c d * r a b) = r c b * t a d - t c b * r a d)
    (a b : Fin 2) :
    (s 0 0 * t 1 1 - s 1 0 * t 0 1) * r a b = r a b * (s 0 0 * t 1 1 - s 1 0 * t 0 1) := by sorry
