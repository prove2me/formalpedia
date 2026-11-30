-- Prove2me | Theorems.hex_68.hex_ce.Thm_GlobalTheory_ClassFin_AdelicPair_exists_mul_mem_family
-- name    : GlobalTheory.ClassFin.AdelicPair.exists_mul_mem_family
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:47:34.929107+00:00
-- url     : https://prove2.me/theorems/68ce2645-a39c-4366-ac78-2dae87026ab6
-- title:
--   Adelic Pair: exists mul mem family
-- statement:
--   The Adelic Pair construction uses the exists mul mem family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/IsFiniteAdeleLikePairElementary.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/IsFiniteAdeleLikePairElementary.lean#L20-L27

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_95.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsFiniteAdeleLikePairElementary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin

theorem GlobalTheory.ClassFin.AdelicPair.exists_mul_mem_family {R : Type} [CommRing R] [Algebra ℚ R] {R₀ : Subring R}
    (h : AdelicPair R R₀) (κ : Type) [Fintype κ] (r : κ → R) :
    ∃ M : ℕ, 0 < M ∧ ∀ k, (M : R) * r k ∈ R₀ := by sorry
