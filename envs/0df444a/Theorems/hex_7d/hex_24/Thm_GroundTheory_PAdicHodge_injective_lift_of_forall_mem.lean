-- Prove2me | Theorems.hex_7d.hex_24.Thm_GroundTheory_PAdicHodge_injective_lift_of_forall_mem
-- name    : GroundTheory.PAdicHodge.injective_lift_of_forall_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:48:01.1295+00:00
-- url     : https://prove2.me/theorems/7d249e43-2dee-5887-9636-a90dc591e495
-- title:
--   PAdic Hodge: injective lift of forall mem
-- statement:
--   The PAdic Hodge construction uses the injective lift of forall mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisTensorKAlg.lean#L135-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisTensorKAlg.lean#L135-L164

import Mathlib
import Definitions.hex_55.hex_a1.Def_GroundTheory_PAdicHodge_BCrisTensorKAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Polynomial TensorProduct
variable {K₀ C E : Type*} [Field K₀] [Field C] [Field E] [Algebra K₀ C] [Algebra K₀ E]
  (j : C →ₐ[K₀] E) (F : IntermediateField K₀ E) (M N : IntermediateField K₀ C)
  (L : Type*) [Field L] [Algebra K₀ L] [Algebra L C] [IsScalarTower K₀ L C]

theorem GroundTheory.PAdicHodge.injective_lift_of_forall_mem [FiniteDimensional K₀ L] [Algebra.IsSeparable K₀ L]
    (hM : ∀ y : C, j y ∈ F → y ∈ M)
    (hN : ∀ x : L, ((minpoly K₀ x).map (algebraMap K₀ N)).Splits)
    (hdisj : (M ⊓ N).LinearDisjoint L) {B : Type*} [CommRing B] [Algebra K₀ B] (g : B →ₐ[K₀] E)
    (hg : Function.Injective g) (hgF : ∀ b, g b ∈ F) :
    Function.Injective (Algebra.TensorProduct.lift (j.comp (IsScalarTower.toAlgHom K₀ L C)) g
      fun _ _ => Commute.all _ _) := by sorry
