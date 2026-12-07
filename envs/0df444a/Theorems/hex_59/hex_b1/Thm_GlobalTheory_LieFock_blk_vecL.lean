-- Prove2me | Theorems.hex_59.hex_b1.Thm_GlobalTheory_LieFock_blk_vecL
-- name    : GlobalTheory.LieFock.blk_vecL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:04:27.154849+00:00
-- url     : https://prove2.me/theorems/59b1e510-5844-500d-8883-fe31a860fc67
-- title:
--   Lie Fock: blk vec L
-- statement:
--   The Lie Fock construction uses the blk vec L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MulNonsingInvCancelRightGram.lean#L202-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MulNonsingInvCancelRightGram.lean#L202-L215

import Mathlib
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_e7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtWeilRepRealOneParamAdelicPoint
import Definitions.hex_cb.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaKernelLieActionThroughWeylAlgebra
import Definitions.hex_c3.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsWeilDatumGeneratorRealOneParamGroup
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_c8.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VacuumFockOfThetaSquareIntegrable
import Definitions.hex_1c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulNonsingInvCancelRightGram
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_1e.hex_23.Thm_GlobalTheory_DefLift_Gen_blk_vecL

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

theorem GlobalTheory.LieFock.blk_vecL (b : O → Matrix (Fin m) (Fin m) ℂ) (a : O → Matrix (Fin n) (Fin n) ℂ) (τ : O)
    (u : Matrix (Fin m) (Fin n) ℂ) :
    blk b a *ᵥ vecL (Pi.single τ u : O → Matrix (Fin m) (Fin n) ℂ) =
      vecL (Pi.single τ (b τ * u * a τ) : O → Matrix (Fin m) (Fin n) ℂ) := by sorry
