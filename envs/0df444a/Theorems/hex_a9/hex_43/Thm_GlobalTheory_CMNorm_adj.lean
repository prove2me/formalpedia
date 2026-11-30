-- Prove2me | Theorems.hex_a9.hex_43.Thm_GlobalTheory_CMNorm_adj
-- name    : GlobalTheory.CMNorm.adj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:46:32.48762+00:00
-- url     : https://prove2.me/theorems/a9430e97-9617-5f84-b5b7-83a1c0c7c8b7
-- title:
--   CMNorm: adj
-- statement:
--   The CMNorm construction uses the adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateLinearTensorModuleDecomposition.lean#L38-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateLinearTensorModuleDecomposition.lean#L38-L48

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
open Matrix
variable {A R Λ : Type} [CommRing A] [CommRing R] [CommRing Λ] [Algebra A R]

theorem GlobalTheory.CMNorm.adj (ι : Λ →+* R) (hspan : Submodule.span A (Set.range ι) = ⊤) (c : Λ →+* Λ)
    (cR : R →ₐ[A] R) (hc : ∀ a, cR (ι a) = ι (c a))
    {κ T : Type} [AddCommGroup T] [Module A T] (ρ : Λ →+* Module.End A T)
    (e : LinearMap.BilinForm A T) (hadj : ∀ a x y, e (ρ a x) y = e x (ρ (c a) y))
    (f : (κ → R) ≃ₗ[A] T) (hf : ∀ a r, f (ι a • r) = ρ a (f r)) (r : R) (x y : κ → R) :
    e (f (r • x)) (f y) = e (f x) (f (cR r • y)) := by sorry
