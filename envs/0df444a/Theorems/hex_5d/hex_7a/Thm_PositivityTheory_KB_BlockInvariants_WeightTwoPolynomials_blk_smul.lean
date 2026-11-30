-- Prove2me | Theorems.hex_5d.hex_7a.Thm_PositivityTheory_KB_BlockInvariants_WeightTwoPolynomials_blk_smul
-- name    : PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials.blk_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:57:25.541018+00:00
-- url     : https://prove2.me/theorems/5d7a15d8-b2a4-46b2-b5c7-938f36ee4da8
-- title:
--   Weight Two Polynomials: blk smul
-- statement:
--   The Weight Two Polynomials construction uses the blk smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/PlacePermOperatorCommutantSpan.lean#L75-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PermutationSigns/PlacePermOperatorCommutantSpan.lean#L75-L76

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
variable {W : Type} [Fintype W] [DecidableEq W] {m q : ℕ}

theorem PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials.blk_smul (a : ℂ) (d : W → Matrix (Fin m) (Fin m) ℂ) : blk (a • d) = a • blk d := by sorry
