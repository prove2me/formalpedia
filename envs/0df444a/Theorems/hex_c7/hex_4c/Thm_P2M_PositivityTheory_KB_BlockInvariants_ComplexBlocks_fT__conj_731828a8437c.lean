-- Prove2me | Theorems.hex_c7.hex_4c.Thm_P2M_PositivityTheory_KB_BlockInvariants_ComplexBlocks_fT__conj_731828a8437c
-- name    : P2M_PositivityTheory_KB_BlockInvariants_ComplexBlocks_fT__conj_731828a8437c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:24:59.993136+00:00
-- url     : https://prove2.me/theorems/c74cac50-73f6-5ba7-add2-a3b288e5c8e9
-- title:
--   P2 M Positivity Theory KB Block Invariants Complex Blocks f T  conj 731828a8437c: P2 M Positivity Theory KB Block Invariants Complex Blocks f T  conj 731828a8437c
-- statement:
--   The P2 M Positivity Theory KB Block Invariants Complex Blocks f T  conj 731828a8437c construction uses the P2 M Positivity Theory KB Block Invariants Complex Blocks f T  conj 731828a8437c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/BlkConjTranspose.lean#L55-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/BlkConjTranspose.lean#L55-L69

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_29.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_BlkConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix UpperTheory.V.KT UpperTheory.V.KL
open Classical
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants PositivityTheory.KB.BlockInvariants.ComplexBlocks
variable {ι : Type} [Fintype ι] {q : ℕ}

theorem P2M_PositivityTheory_KB_BlockInvariants_ComplexBlocks_fT__conj_731828a8437c (A : Matrix (Fin q → ι) (Fin q → ι) ℂ) (P : Matrix ι ι ℂ) (B : Fin q → Matrix ι ι ℂ) :
    fT' A (fun i => P * B i * Pᴴ) = fT' (tp q Pᵀ * A * tp q (P.map star)) B := by sorry

alias «PositivityTheory».«KB».«BlockInvariants».«ComplexBlocks».«fT'_conj» := P2M_PositivityTheory_KB_BlockInvariants_ComplexBlocks_fT__conj_731828a8437c
