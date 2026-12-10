-- Prove2me | Theorems.hex_b3.hex_d3.Thm_GlobalTheory_PDiv_exists_pow_eq_zero_of_eval
-- name    : GlobalTheory.PDiv.exists_pow_eq_zero_of_eval
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T10:08:18.575206+00:00
-- url     : https://prove2.me/theorems/b3d3b852-1d3d-5f42-b224-1f2d06f4ed69
-- title:
--   PDiv: exists pow eq zero of eval
-- statement:
--   The PDiv construction uses the exists pow eq zero of eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VectorExtensionSurjectiveField.lean#L43-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VectorExtensionSurjectiveField.lean#L43-L54

import Mathlib
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_0b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigOfOmegaInjectiveOfEqZero
import Definitions.hex_39.hex_e4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniquePairsToTower_c0fcb6aee1943f7a
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_a1.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneRanksFieldCharPStatement
import Definitions.hex_a3.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorExtensionSurjectiveField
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

theorem GlobalTheory.PDiv.exists_pow_eq_zero_of_eval [IsAlgClosed k] (A : Type) [CommRing A] [Algebra k A]
    [Module.Finite k A] : ∃ m : ℕ, ∀ a : A, (∀ x : A →ₐ[k] k, x a = 0) → a ^ m = 0 := by sorry
