-- Prove2me | Theorems.hex_be.hex_e5.Thm_GlobalTheory_PDiv_exists_prim_pow_of_isAlgClosed
-- name    : GlobalTheory.PDiv.exists_prim_pow_of_isAlgClosed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T10:16:24.905649+00:00
-- url     : https://prove2.me/theorems/bee56256-21c3-51a6-b4b9-b1092a62ab55
-- title:
--   PDiv: exists prim pow of is Alg Closed
-- statement:
--   The PDiv construction uses the exists prim pow of is Alg Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VectorExtensionSurjectiveField.lean#L75-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VectorExtensionSurjectiveField.lean#L75-L112

import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_0b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigOfOmegaInjectiveOfEqZero
import Definitions.hex_39.hex_e4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniquePairsToTower_c0fcb6aee1943f7a
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_a1.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneRanksFieldCharPStatement
import Definitions.hex_a3.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorExtensionSurjectiveField
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv CategoryTheory
open GlobalTheory
open GlobalTheory.PDiv
variable {k : Type} [Field k]
variable {p : ℕ} [hp : Fact p.Prime] {A B : Type} [CommRing A] [Bialgebra k A] [CommRing B]
  [Bialgebra k B]

theorem GlobalTheory.PDiv.exists_prim_pow_of_isAlgClosed [IsAlgClosed k] (h : (p : k) = 0) [IsCocomm k A]
    [IsCocomm k B] [Module.Finite k A] [Module.Finite k B]
    (hA : ∀ x : WithConv (A →ₐ[k] k), x ^ p = 1) (hB : ∀ x : WithConv (B →ₐ[k] k), x ^ p = 1)
    (φ : B →ₐc[k] A) (hφ : Function.Surjective φ) :
    ∃ n : ℕ, ∀ b : A, cobOne k A b = 0 → ∃ c : B, cobOne k B c = 0 ∧ φ c = b ^ p ^ n := by sorry
