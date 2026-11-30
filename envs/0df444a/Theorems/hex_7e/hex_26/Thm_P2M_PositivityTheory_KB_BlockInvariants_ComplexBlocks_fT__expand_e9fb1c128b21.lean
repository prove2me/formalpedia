-- Prove2me | Theorems.hex_7e.hex_26.Thm_P2M_PositivityTheory_KB_BlockInvariants_ComplexBlocks_fT__expand_e9fb1c128b21
-- name    : P2M_PositivityTheory_KB_BlockInvariants_ComplexBlocks_fT__expand_e9fb1c128b21
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:25:01.078504+00:00
-- url     : https://prove2.me/theorems/7e26e83e-6401-5b6d-88fe-253fed90e45a
-- title:
--   P2 M Positivity Theory KB Block Invariants Complex Blocks f T  expand e9fb1c128b21: P2 M Positivity Theory KB Block Invariants Complex Blocks f T  expand e9fb1c128b21
-- statement:
--   The P2 M Positivity Theory KB Block Invariants Complex Blocks f T  expand e9fb1c128b21 construction uses the P2 M Positivity Theory KB Block Invariants Complex Blocks f T  expand e9fb1c128b21 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/BlkConjTranspose.lean#L256-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/BlkConjTranspose.lean#L256-L268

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
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
variable {q : ℕ}

theorem P2M_PositivityTheory_KB_BlockInvariants_ComplexBlocks_fT__expand_e9fb1c128b21 (A : Matrix (Fin q → Ix (InfinitePlace L) N) (Fin q → Ix (InfinitePlace L) N) ℂ)
    (Z : Fin q → InfinitePlace L → Matrix (Fin N) (Fin N) ℂ) :
    fT' A (fun i => blk (Z i)) =
      ∑ κ : Fin q → K L N, (∏ i, lc (κ i) (blk (Z i))) * fT' A (fun i => blk fun w => mat (MH (κ i)) w) := by sorry

alias «PositivityTheory».«KB».«BlockInvariants».«ComplexBlocks».«fT'_expand» := P2M_PositivityTheory_KB_BlockInvariants_ComplexBlocks_fT__expand_e9fb1c128b21
