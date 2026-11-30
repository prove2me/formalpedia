-- Prove2me | Theorems.hex_56.hex_91.Thm_GlobalTheory_CompanionTheory_TensorPushout_tensor_equiv_baseChange_tensor
-- name    : GlobalTheory.CompanionTheory.TensorPushout.tensor_equiv_baseChange_tensor
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:52:43.446114+00:00
-- url     : https://prove2.me/theorems/5691f62c-3daf-4def-b1c6-6e7e141165b3
-- title:
--   Tensor Pushout: tensor equiv base Change tensor
-- statement:
--   The Tensor Pushout construction uses the tensor equiv base Change tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TensorEquivBaseChangeTensor.lean#L6-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TensorEquivBaseChangeTensor.lean#L6-L22

import Mathlib
import Definitions.hex_ae.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorEquivBaseChangeTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TensorPushout

theorem GlobalTheory.CompanionTheory.TensorPushout.tensor_equiv_baseChange_tensor :
    ∀ (K A B R X Y : Type) [CommRing K] [CommRing A] [CommRing B] [CommRing R] [Algebra K A]
      [Algebra K B] [Algebra K R] [Algebra A R] [Algebra B R] [IsScalarTower K A R]
      [IsScalarTower K B R] [Algebra.IsPushout K A B R] [AddCommGroup X] [Module K X] [Module A X]
      [IsScalarTower K A X] [AddCommGroup Y] [Module K Y] [Module B Y] [IsScalarTower K B Y],
      ∃ t : X ⊗[K] Y ≃ₗ[K] (R ⊗[A] X) ⊗[R] (R ⊗[B] Y),
        ∀ x y, t (x ⊗ₜ y) = ((1 : R) ⊗ₜ[A] x) ⊗ₜ[R] ((1 : R) ⊗ₜ[B] y) := by sorry
