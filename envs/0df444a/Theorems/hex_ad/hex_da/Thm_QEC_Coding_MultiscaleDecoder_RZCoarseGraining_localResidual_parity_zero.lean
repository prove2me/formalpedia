-- Prove2me | Theorems.hex_ad.hex_da.Thm_QEC_Coding_MultiscaleDecoder_RZCoarseGraining_localResidual_parity_zero
-- name    : QEC.Coding.MultiscaleDecoder.RZCoarseGraining.localResidual_parity_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T13:26:39.155476+00:00
-- url     : https://prove2.me/theorems/addae793-2cd9-4e56-9c89-14d6252f9a02
-- title:
--   RZCoarse Graining: local Residual parity zero
-- statement:
--   The RZCoarse Graining construction uses the local Residual parity zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FourDimensionalToricCode/Decoder/RZCoarseGraining.lean#L279-L292
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FourDimensionalToricCode/Decoder/RZCoarseGraining.lean#L279-L292

import Definitions.hex_e4.hex_b5.Def_QEC_Coding_FourDimensionalToricCode_Decoder_Multiscale
import Definitions.hex_a0.hex_1a.Def_QEC_Coding_FourDimensionalToricCode_Decoder_RZCoarseGraining
set_option autoImplicit false
open QEC
open QEC.Coding
open QEC.Coding.MultiscaleDecoder
open QEC.Coding.MultiscaleDecoder.RZCoarseGraining
open scoped BigOperators
universe u v
variable {depth : Nat}
variable {C0 C1 C2 : LevelIndex depth → Type u}
variable [∀ i, Fintype (C0 i)] [∀ i, Fintype (C1 i)]
  [∀ i, Fintype (C2 i)]
variable [∀ i, DecidableEq (C1 i)] [∀ i, DecidableEq (C2 i)]
variable {D : BDL26DecoderData depth C0 C1 C2}
variable {i : StepIndex depth}
variable {V : Type v} [Fintype V] [DecidableEq V]
open RZCoarseGrainingData

theorem QEC.Coding.MultiscaleDecoder.RZCoarseGraining.localResidual_parity_zero
    (A : RZCoarseGrainingData D i V)
    (z : C2 i.castSucc)
    (sigma : D.family.Cochain2 i.succ) :
    ∑ p ∈ A.coarseRegion z, localResidual A z sigma p = 0 := by sorry
