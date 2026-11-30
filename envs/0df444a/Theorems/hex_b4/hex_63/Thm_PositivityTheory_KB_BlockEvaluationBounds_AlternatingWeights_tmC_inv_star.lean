-- Prove2me | Theorems.hex_b4.hex_63.Thm_PositivityTheory_KB_BlockEvaluationBounds_AlternatingWeights_tmC_inv_star
-- name    : PositivityTheory.KB.BlockEvaluationBounds.AlternatingWeights.tmC_inv_star
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:34:42.437231+00:00
-- url     : https://prove2.me/theorems/b463a088-ff66-531a-b4ea-5897b738a554
-- title:
--   Alternating Weights: tm C inv star
-- statement:
--   The Alternating Weights construction uses the tm C inv star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/OddWeightCycles/Weights.lean#L26-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/OddWeightCycles/Weights.lean#L26-L41

import Definitions.hex_8b.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_OddWeightCycles_WOneOdd
import Definitions.hex_22.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_Weights
import Definitions.hex_0e.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_OddWeightCycles_Weights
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
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockEvaluationBounds
open BlockInvariants BlockInvariants.AlternatingWeights
open PositivityTheory.KB.BlockEvaluationBounds.AlternatingWeights
variable {L : Type} [Field L] [NumberField L]

theorem PositivityTheory.KB.BlockEvaluationBounds.AlternatingWeights.tmC_inv_star {N q : ℕ} (ρ : Equiv.Perm (Fin q)) (w0 : InfinitePlace L) (Y : Fin q → HS L N) :
    tmC ρ⁻¹ (fun _ => w0) Y = star (tmC ρ (fun _ => w0) Y) := by sorry
