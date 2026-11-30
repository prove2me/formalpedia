-- Prove2me | Theorems.hex_d8.hex_94.Thm_P2M_PositivityTheory_KB_BlockInvariants_WeightTwoPolynomials_perm__apply_3ec9fef5ec4d
-- name    : P2M_PositivityTheory_KB_BlockInvariants_WeightTwoPolynomials_perm__apply_3ec9fef5ec4d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:57:21.337273+00:00
-- url     : https://prove2.me/theorems/d894461b-6ca8-5735-80cf-98b6ad226a8e
-- title:
--   P2 M Positivity Theory KB Block Invariants Weight Two Polynomials perm  apply 3ec9fef5ec4d: P2 M Positivity Theory KB Block Invariants Weight Two Polynomials perm  apply 3ec9fef5ec4d
-- statement:
--   The P2 M Positivity Theory KB Block Invariants Weight Two Polynomials perm  apply 3ec9fef5ec4d construction uses the P2 M Positivity Theory KB Block Invariants Weight Two Polynomials perm  apply 3ec9fef5ec4d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/PlacePermOperatorCommutantSpan.lean#L186-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/PlacePermOperatorCommutantSpan.lean#L186-L187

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

theorem P2M_PositivityTheory_KB_BlockInvariants_WeightTwoPolynomials_perm__apply_3ec9fef5ec4d (σ : Equiv.Perm (Fin q)) (w : Fin q → W) (I J : Fin q → Ix W m) :
    perm' σ w I J = if (∀ i, (I i).1 = w i) ∧ J = I ∘ σ then 1 else 0 := by sorry

alias «PositivityTheory».«KB».«BlockInvariants».«WeightTwoPolynomials».«perm'_apply» := P2M_PositivityTheory_KB_BlockInvariants_WeightTwoPolynomials_perm__apply_3ec9fef5ec4d
