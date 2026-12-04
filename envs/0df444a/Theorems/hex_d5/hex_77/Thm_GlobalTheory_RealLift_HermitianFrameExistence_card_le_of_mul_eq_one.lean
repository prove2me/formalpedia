-- Prove2me | Theorems.hex_d5.hex_77.Thm_GlobalTheory_RealLift_HermitianFrameExistence_card_le_of_mul_eq_one
-- name    : GlobalTheory.RealLift.HermitianFrameExistence.card_le_of_mul_eq_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T16:48:34.815813+00:00
-- url     : https://prove2.me/theorems/d57790ba-3ec0-5975-875d-ba60cb783c2e
-- title:
--   Hermitian Frame Existence: card le of mul eq one
-- statement:
--   The Hermitian Frame Existence construction uses the card le of mul eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartanEigenOrthonormalFrameExists.lean#L67-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartanEigenOrthonormalFrameExists.lean#L67-L73

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_1f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisAdaptedToCartanInvolution
import Definitions.hex_d2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanEigenOrthonormalFrameExists
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.RealLift GlobalTheory.RealLift.HermitianFrameExistence
open Matrix
open scoped ComplexOrder

theorem GlobalTheory.RealLift.HermitianFrameExistence.card_le_of_mul_eq_one {m k : Type} [Fintype m] [Fintype k] [DecidableEq m] (X : Matrix m k ℂ)
    (Y : Matrix k m ℂ) (h : X * Y = 1) : Fintype.card m ≤ Fintype.card k := by sorry
