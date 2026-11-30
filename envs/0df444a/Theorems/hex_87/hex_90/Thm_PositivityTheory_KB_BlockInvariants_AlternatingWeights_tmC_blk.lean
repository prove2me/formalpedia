-- Prove2me | Theorems.hex_87.hex_90.Thm_PositivityTheory_KB_BlockInvariants_AlternatingWeights_tmC_blk
-- name    : PositivityTheory.KB.BlockInvariants.AlternatingWeights.tmC_blk
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:25:02.72138+00:00
-- url     : https://prove2.me/theorems/87908261-4282-5a2e-863e-102841be5a48
-- title:
--   Alternating Weights: tm C blk
-- statement:
--   The Alternating Weights construction uses the tm C blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/Weights.lean#L131-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/Weights.lean#L131-L161

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_22.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_Weights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open scoped Kronecker
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
open PositivityTheory.KB.BlockInvariants.AlternatingWeights
variable {L : Type} [Field L] [NumberField L]

theorem PositivityTheory.KB.BlockInvariants.AlternatingWeights.tmC_blk {d n q : ℕ} (σ : Equiv.Perm (Fin q)) (w : Fin q → InfinitePlace L) (Y : Fin q → HS L n) :
    tmC (N := d * n) σ w (fun i => blkL d n (Y i)) = ((d ^ ncyc σ : ℕ) : ℂ) * tmC σ w Y := by sorry
