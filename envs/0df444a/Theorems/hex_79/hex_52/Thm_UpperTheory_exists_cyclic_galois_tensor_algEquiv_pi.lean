-- Prove2me | Theorems.hex_79.hex_52.Thm_UpperTheory_exists_cyclic_galois_tensor_algEquiv_pi
-- name    : UpperTheory.exists_cyclic_galois_tensor_algEquiv_pi
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:31:10.656614+00:00
-- url     : https://prove2.me/theorems/7952247e-91cb-41ec-ac01-7c6b20ad41c8
-- title:
--   Upper Theory: exists cyclic galois tensor alg Equiv pi
-- statement:
--   The Upper Theory construction uses the exists cyclic galois tensor alg Equiv pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Splittings/ExistsCyclicGaloisTensorAlgEquivPi.lean#L67-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Splittings/ExistsCyclicGaloisTensorAlgEquivPi.lean#L67-L93

import Mathlib
import Definitions.hex_34.hex_be.Def_Development_AutomorphicArithmetic_Splittings_ExistsCyclicGaloisTensorAlgEquivPi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Polynomial

theorem UpperTheory.exists_cyclic_galois_tensor_algEquiv_pi :
    ∀ (F E K : Type) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E] [IsCyclic (E ≃ₐ[F] E)] [Field K] [Algebra F K], ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L) (_ : IsGalois K L) (I : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Nonempty I), IsCyclic (L ≃ₐ[K] L) ∧ Nonempty (K ⊗[F] E ≃ₐ[K] (I → L)) := by sorry
