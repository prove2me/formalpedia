-- Prove2me | Theorems.hex_5d.hex_96.Thm_PositivityTheory_KB_BlockInvariants_AlternatingWeights_tmC_pad
-- name    : PositivityTheory.KB.BlockInvariants.AlternatingWeights.tmC_pad
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:25:04.850528+00:00
-- url     : https://prove2.me/theorems/5d965d1a-b70b-584d-becf-1f4633dcb931
-- title:
--   Alternating Weights: tm C pad
-- statement:
--   The Alternating Weights construction uses the tm C pad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/Weights.lean#L88-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/Weights.lean#L88-L108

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

theorem PositivityTheory.KB.BlockInvariants.AlternatingWeights.tmC_pad {n M q : ℕ} (hnm : n ≤ M) (σ : Equiv.Perm (Fin q)) (w : Fin q → InfinitePlace L)
    (Y : Fin q → HS L n) : tmC (N := M) σ w (fun i => padL n M (Y i)) = tmC σ w Y := by sorry
