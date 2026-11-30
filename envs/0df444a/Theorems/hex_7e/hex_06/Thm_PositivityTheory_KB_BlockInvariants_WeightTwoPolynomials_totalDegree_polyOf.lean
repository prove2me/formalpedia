-- Prove2me | Theorems.hex_7e.hex_06.Thm_PositivityTheory_KB_BlockInvariants_WeightTwoPolynomials_totalDegree_polyOf
-- name    : PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials.totalDegree_polyOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:59:02.032005+00:00
-- url     : https://prove2.me/theorems/7e061b62-a733-58f3-98b9-738d0a380e37
-- title:
--   Weight Two Polynomials: total Degree poly Of
-- statement:
--   The Weight Two Polynomials construction uses the total Degree poly Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/PlacePermOperatorCommutantSpan.lean#L43-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/PlacePermOperatorCommutantSpan.lean#L43-L51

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
open MvPolynomial

theorem PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials.totalDegree_polyOf {K : Type} [Fintype K]
    (φ : Matrix (Fin q → ι) (Fin q → ι) ℂ →ₗ[ℂ] ℂ) (M : K → Matrix ι ι ℂ) :
    (polyOf φ M).totalDegree ≤ q := by sorry
