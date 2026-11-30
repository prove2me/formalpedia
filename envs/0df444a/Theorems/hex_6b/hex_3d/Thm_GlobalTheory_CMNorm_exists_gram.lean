-- Prove2me | Theorems.hex_6b.hex_3d.Thm_GlobalTheory_CMNorm_exists_gram
-- name    : GlobalTheory.CMNorm.exists_gram
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:47:22.093062+00:00
-- url     : https://prove2.me/theorems/6b3d7ce0-3a54-5870-b0be-7afdce8732b1
-- title:
--   CMNorm: exists gram
-- statement:
--   The CMNorm construction uses the exists gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateLinearTensorModuleDecomposition.lean#L109-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateLinearTensorModuleDecomposition.lean#L109-L162

import Mathlib
import Definitions.hex_6e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateLinearTensorModuleDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CMNorm
variable {A R Λ : Type} [CommRing A] [CommRing R] [CommRing Λ] [Algebra A R]

theorem GlobalTheory.CMNorm.exists_gram (cR : R →ₐ[A] R) (hcc : ∀ r, cR (cR r) = r) (l : R →ₗ[A] A)
    (hinj : ∀ t, (∀ r, l (r * t) = 0) → t = 0)
    (honto : ∀ g : R →ₗ[A] A, ∃ t, ∀ r, g r = l (r * t))
    {κ T : Type} [Fintype κ] [DecidableEq κ] [AddCommGroup T] [Module A T]
    (e : LinearMap.BilinForm A T) (he : Function.Surjective e) (f : (κ → R) ≃ₗ[A] T)
    (hadj : ∀ (r : R) x y, e (f (r • x)) (f y) = e (f x) (f (cR r • y))) :
    ∃ H : Matrix κ κ R, IsUnit H.det ∧
      ∀ (r : R) x y, e (f (r • x)) (f y) = l (r * ∑ i, ∑ j, x i * H i j * cR (y j)) := by sorry
