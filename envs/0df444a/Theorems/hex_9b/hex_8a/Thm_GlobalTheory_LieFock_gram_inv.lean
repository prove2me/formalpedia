-- Prove2me | Theorems.hex_9b.hex_8a.Thm_GlobalTheory_LieFock_gram_inv
-- name    : GlobalTheory.LieFock.gram_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:23:43.633291+00:00
-- url     : https://prove2.me/theorems/9b8a6df1-2aa6-5e11-915a-e27ab0fe60d9
-- title:
--   Lie Fock: gram inv
-- statement:
--   The Lie Fock construction uses the gram inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MulNonsingInvCancelRightGram.lean#L269-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MulNonsingInvCancelRightGram.lean#L269-L271

import Mathlib
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_e7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtWeilRepRealOneParamAdelicPoint
import Definitions.hex_cb.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaKernelLieActionThroughWeylAlgebra
import Definitions.hex_c3.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsWeilDatumGeneratorRealOneParamGroup
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_c8.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VacuumFockOfThetaSquareIntegrable
import Definitions.hex_1c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulNonsingInvCancelRightGram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieFock
open Matrix GlobalTheory.RealWeil GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators
variable {O : Type} [Fintype O] [DecidableEq O] {m n : ℕ}
variable {F G X : Matrix (Fin n) (Fin n) ℂ} {ε : Fin n → Bool}

theorem GlobalTheory.LieFock.gram_inv (hF : IsUnit F.det) (hG : Fᴴ * Formalism.REAL.Jm ε * F = G) : F * G⁻¹ * Fᴴ = Formalism.REAL.Jm ε := by sorry
