-- Prove2me | Theorems.hex_72.hex_76.Thm_PositivityTheory_KB_BlockInvariants_ComplexBlocks_tp_blk_supp
-- name    : PositivityTheory.KB.BlockInvariants.ComplexBlocks.tp_blk_supp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:26:21.335811+00:00
-- url     : https://prove2.me/theorems/7276f55b-cd1c-468f-ba95-f13cf8575f81
-- title:
--   Complex Blocks: tp blk supp
-- statement:
--   The Complex Blocks construction uses the tp blk supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/BlkConjTranspose.lean#L114-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/BlkConjTranspose.lean#L114-L117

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
variable {W : Type} [Fintype W] {m : ℕ}

theorem PositivityTheory.KB.BlockInvariants.ComplexBlocks.tp_blk_supp {q : ℕ} (e : W → Matrix (Fin m) (Fin m) ℂ) (X Y : Fin q → Ix W m)
    (h : tp q (blk e) X Y ≠ 0) (i : Fin q) : (X i).1 = (Y i).1 := by sorry
