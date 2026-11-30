-- Prove2me | Theorems.hex_89.hex_1b.Thm_PositivityTheory_KB_BlockInvariants_WeightTwoPolynomials_sum_perm_mt
-- name    : PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials.sum_perm_mt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:59:01.184999+00:00
-- url     : https://prove2.me/theorems/891bce43-3f1f-51e9-afa8-1a041cea9aea
-- title:
--   Weight Two Polynomials: sum perm mt
-- statement:
--   The Weight Two Polynomials construction uses the sum perm mt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/PlacePermOperatorCommutantSpan.lean#L301-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/PlacePermOperatorCommutantSpan.lean#L301-L315

import Definitions.hex_f7.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_MatDefs
import Definitions.hex_96.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PlacePermOperatorCommutantSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
open PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials
variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ}

theorem PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials.sum_perm_mt (x : Fin q → Matrix ι ι ℂ) (I J : Fin q → ι)
    (hx : ∀ j, x j = Matrix.single (I j) (J j) 1) :
    ∑ σ : Equiv.Perm (Fin q), mt (fun j => x (σ j)) = symU I J := by sorry
