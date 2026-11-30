-- Prove2me | Theorems.hex_5a.hex_68.Thm_PositivityTheory_KB_BlockInvariants_AlternatingWeights_card_inv
-- name    : PositivityTheory.KB.BlockInvariants.AlternatingWeights.card_inv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:25:41.66962+00:00
-- url     : https://prove2.me/theorems/5a680303-7b33-5bf1-bec2-478b0942c19a
-- title:
--   Alternating Weights: card inv
-- statement:
--   The Alternating Weights construction uses the card inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/Weights.lean#L110-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/Weights.lean#L110-L129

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

theorem PositivityTheory.KB.BlockInvariants.AlternatingWeights.card_inv (d q : ℕ) (σ : Equiv.Perm (Fin q)) :
    Fintype.card {β : Fin q → Fin d // ∀ i, β i = β (σ i)} = d ^ ncyc σ := by sorry
