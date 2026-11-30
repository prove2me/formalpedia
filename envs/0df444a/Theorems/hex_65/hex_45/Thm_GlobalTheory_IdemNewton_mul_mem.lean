-- Prove2me | Theorems.hex_65.hex_45.Thm_GlobalTheory_IdemNewton_mul_mem
-- name    : GlobalTheory.IdemNewton.mul_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:17:38.16786+00:00
-- url     : https://prove2.me/theorems/65454f82-c309-48f4-87b9-9d32bbb33602
-- title:
--   Idem Newton: mul mem
-- statement:
--   The Idem Newton construction uses the mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdempotentLiftAdicCompleteFreeAlgebra.lean#L39-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdempotentLiftAdicCompleteFreeAlgebra.lean#L39-L45

import Mathlib
import Definitions.hex_03.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentLiftAdicCompleteFreeAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open scoped TensorProduct
open GlobalTheory GlobalTheory.IdemNewton
variable {A : Type} [CommRing A] {Λ : Type} [Ring Λ] [Algebra A Λ]

theorem GlobalTheory.IdemNewton.mul_mem {J K : Ideal A} {z y : Λ} (hz : z ∈ J • (⊤ : Submodule A Λ))
    (hy : y ∈ K • (⊤ : Submodule A Λ)) : z * y ∈ (J * K) • (⊤ : Submodule A Λ) := by sorry
