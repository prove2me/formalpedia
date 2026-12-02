-- Prove2me | Theorems.hex_59.hex_94.Thm_GlobalTheory_PicCech_sum_tmul_mul_sum_tmul
-- name    : GlobalTheory.PicCech.sum_tmul_mul_sum_tmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:24:57.245173+00:00
-- url     : https://prove2.me/theorems/5994730d-7be9-552b-821e-a9081deb0bf9
-- title:
--   Pic Cech: sum tmul mul sum tmul
-- statement:
--   The Pic Cech construction uses the sum tmul mul sum tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitDescentCocycleDescendedSubmoduleEq.lean#L39-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitDescentCocycleDescendedSubmoduleEq.lean#L39-L50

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

theorem GlobalTheory.PicCech.sum_tmul_mul_sum_tmul {ι : Type} [Fintype ι] (x y : ι → B) (hs : ∑ i, x i * y i = 1)
    (hxy : ∀ i j, x i * y j ∈ (1 : Submodule A B)) :
    (∑ i, x i ⊗ₜ[A] y i) * (∑ j, y j ⊗ₜ[A] x j) = 1 := by sorry
