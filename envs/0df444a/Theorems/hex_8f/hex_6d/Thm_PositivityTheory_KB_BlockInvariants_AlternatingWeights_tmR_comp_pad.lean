-- Prove2me | Theorems.hex_8f.hex_6d.Thm_PositivityTheory_KB_BlockInvariants_AlternatingWeights_tmR_comp_pad
-- name    : PositivityTheory.KB.BlockInvariants.AlternatingWeights.tmR_comp_pad
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:25:41.282655+00:00
-- url     : https://prove2.me/theorems/8f6d1c6d-37f4-5ba2-a20d-d3158f71d254
-- title:
--   Alternating Weights: tm R comp pad
-- statement:
--   The Alternating Weights construction uses the tm R comp pad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/Weights.lean#L231-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/Weights.lean#L231-L234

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

theorem PositivityTheory.KB.BlockInvariants.AlternatingWeights.tmR_comp_pad {L : Type} [Field L] [NumberField L] {n M q : ℕ} (hnm : n ≤ M) (x : Pat L q) :
    (tmR (N := M) x.1 x.2.1 x.2.2).compContinuousLinearMap (fun _ => padL n M) = tmR (N := n) x.1 x.2.1 x.2.2 := by sorry
