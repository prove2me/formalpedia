-- Prove2me | Theorems.hex_9b.hex_67.Thm_P2M_PositivityTheory_KB_BlockInvariants_WeightTwoPolynomials_perm__mul_bca0f407e2dc
-- name    : P2M_PositivityTheory_KB_BlockInvariants_WeightTwoPolynomials_perm__mul_bca0f407e2dc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:57:26.922222+00:00
-- url     : https://prove2.me/theorems/9b672fa3-570a-59ea-bd8b-dcc97daa1c4d
-- title:
--   P2 M Positivity Theory KB Block Invariants Weight Two Polynomials perm  mul bca0f407e2dc: P2 M Positivity Theory KB Block Invariants Weight Two Polynomials perm  mul bca0f407e2dc
-- statement:
--   The P2 M Positivity Theory KB Block Invariants Weight Two Polynomials perm  mul bca0f407e2dc construction uses the P2 M Positivity Theory KB Block Invariants Weight Two Polynomials perm  mul bca0f407e2dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/PlacePermOperatorCommutantSpan.lean#L207-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/PlacePermOperatorCommutantSpan.lean#L207-L222

import Definitions.hex_f7.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_MatDefs
import Definitions.hex_96.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PlacePermOperatorCommutantSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
open PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials
variable {W : Type} [Fintype W] [DecidableEq W] {m q : ℕ}

theorem P2M_PositivityTheory_KB_BlockInvariants_WeightTwoPolynomials_perm__mul_bca0f407e2dc (Z : Matrix (Fin q → Ix W m) (Fin q → Ix W m) ℂ) (σ : Equiv.Perm (Fin q))
    (w : Fin q → W) (A B : Fin q → Ix W m) :
    (perm' σ w * Z : Matrix (Fin q → Ix W m) (Fin q → Ix W m) ℂ) A B =
      if (∀ i, (A i).1 = w i) then Z (A ∘ σ) B else 0 := by sorry

alias «PositivityTheory».«KB».«BlockInvariants».«WeightTwoPolynomials».«perm'_mul» := P2M_PositivityTheory_KB_BlockInvariants_WeightTwoPolynomials_perm__mul_bca0f407e2dc
