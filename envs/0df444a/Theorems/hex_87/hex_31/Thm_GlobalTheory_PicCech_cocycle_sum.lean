-- Prove2me | Theorems.hex_87.hex_31.Thm_GlobalTheory_PicCech_cocycle_sum
-- name    : GlobalTheory.PicCech.cocycle_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:24:57.233616+00:00
-- url     : https://prove2.me/theorems/87314e2f-ab76-52d0-b4ec-e96006b26286
-- title:
--   Pic Cech: cocycle sum
-- statement:
--   The Pic Cech construction uses the cocycle sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitDescentCocycleDescendedSubmoduleEq.lean#L52-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitDescentCocycleDescendedSubmoduleEq.lean#L52-L65

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_f8.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitDescentCocycleDescendedSubmoduleEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.PicCech
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

theorem GlobalTheory.PicCech.cocycle_sum {ι : Type} [Fintype ι] (x y : ι → B) (hs : ∑ i, x i * y i = 1)
    (hyx : ∀ i j, y i * x j ∈ (1 : Submodule A B)) :
    Algebra.TensorProduct.map (AlgHom.id A B) (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B) (∑ i, x i ⊗ₜ[A] y i) =
    Algebra.TensorProduct.map (AlgHom.id A B) (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B) (∑ i, x i ⊗ₜ[A] y i) *
      (Algebra.TensorProduct.includeRight : B ⊗[A] B →ₐ[A] B ⊗[A] (B ⊗[A] B)) (∑ i, x i ⊗ₜ[A] y i) := by sorry
