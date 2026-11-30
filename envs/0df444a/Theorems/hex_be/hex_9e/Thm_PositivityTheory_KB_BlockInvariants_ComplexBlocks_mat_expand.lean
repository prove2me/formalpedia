-- Prove2me | Theorems.hex_be.hex_9e.Thm_PositivityTheory_KB_BlockInvariants_ComplexBlocks_mat_expand
-- name    : PositivityTheory.KB.BlockInvariants.ComplexBlocks.mat_expand
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:25:58.73084+00:00
-- url     : https://prove2.me/theorems/be9efbce-fd22-57c2-9434-06a836437d26
-- title:
--   Complex Blocks: mat expand
-- statement:
--   The Complex Blocks construction uses the mat expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/BlkConjTranspose.lean#L170-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/BlkConjTranspose.lean#L170-L176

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

theorem PositivityTheory.KB.BlockInvariants.ComplexBlocks.mat_expand (z : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    ∑ a, ∑ b, ∑ ε, (c1 ε * z a b + c2 ε * z b a) * Mm a b ε i j = z i j := by sorry
