-- Prove2me | Theorems.hex_bf.hex_72.Thm_GlobalTheory_exists_one_tmul_eq_of_isIntegral_smooth_fractionField
-- name    : GlobalTheory.exists_one_tmul_eq_of_isIntegral_smooth_fractionField
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:25:49.907685+00:00
-- url     : https://prove2.me/theorems/bf729742-5191-40e6-b990-15b5fab87a67
-- title:
--   Global Theory: exists one tmul eq of is Integral smooth fraction Field
-- statement:
--   The Global Theory construction uses the exists one tmul eq of is Integral smooth fraction Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleIntegralClosureTensorOfEtaleOfIsIntegral.lean#L7-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleIntegralClosureTensorOfEtaleOfIsIntegral.lean#L7-L34

import Mathlib
import Definitions.hex_4b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleIntegralClosureTensorOfEtaleOfIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
open GlobalTheory

theorem GlobalTheory.exists_one_tmul_eq_of_isIntegral_smooth_fractionField
    (R K B : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [Algebra R K]
    [IsFractionRing R K] [CommRing B] [Algebra R B] [Algebra.Smooth R B]
    (x : K ⊗[R] B) (hx : IsIntegral R x) : ∃ b : B, x = (1 : K) ⊗ₜ[R] b := by sorry
