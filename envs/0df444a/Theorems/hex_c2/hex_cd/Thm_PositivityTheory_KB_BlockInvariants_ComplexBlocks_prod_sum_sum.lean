-- Prove2me | Theorems.hex_c2.hex_cd.Thm_PositivityTheory_KB_BlockInvariants_ComplexBlocks_prod_sum_sum
-- name    : PositivityTheory.KB.BlockInvariants.ComplexBlocks.prod_sum_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:25:00.394889+00:00
-- url     : https://prove2.me/theorems/c2cda127-5146-5a84-91a1-353e8238b830
-- title:
--   Complex Blocks: prod sum sum
-- statement:
--   The Complex Blocks construction uses the prod sum sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/BlkConjTranspose.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/BlkConjTranspose.lean#L17-L21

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

theorem PositivityTheory.KB.BlockInvariants.ComplexBlocks.prod_sum_sum (g : Fin q → ι → ι → ℂ) :
    ∏ i, (∑ x, ∑ y, g i x y) = ∑ I : Fin q → ι, ∑ J : Fin q → ι, ∏ i, g i (I i) (J i) := by sorry
