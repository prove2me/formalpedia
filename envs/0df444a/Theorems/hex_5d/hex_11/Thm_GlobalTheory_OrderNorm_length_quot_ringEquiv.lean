-- Prove2me | Theorems.hex_5d.hex_11.Thm_GlobalTheory_OrderNorm_length_quot_ringEquiv
-- name    : GlobalTheory.OrderNorm.length_quot_ringEquiv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:07:18.128203+00:00
-- url     : https://prove2.me/theorems/5d118370-7110-507c-8bbb-b9703a5af23d
-- title:
--   Order Norm: length quot ring Equiv
-- statement:
--   The Order Norm construction uses the length quot ring Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinsumLengthMulLogCardEqNegLogAdicAbvNorm.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FinsumLengthMulLogCardEqNegLogAdicAbvNorm.lean#L11-L19

import Mathlib
import Definitions.hex_4b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsDiscreteValuationRingLocalizationOfIsDedekindD
import Definitions.hex_2c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_OrdFracEqValuationInvOfIsLocalization
import Definitions.hex_0e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinsumLengthMulLogCardEqNegLogAdicAbvNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsLocalRing IsDiscreteValuationRing
open GlobalTheory
open GlobalTheory.OrderNorm

theorem GlobalTheory.OrderNorm.length_quot_ringEquiv {T U : Type*} [CommRing T] [CommRing U] (e : T ≃+* U) (x : T) :
    Module.length T (T ⧸ Ideal.span {x}) = Module.length U (U ⧸ Ideal.span {e x}) := by sorry
