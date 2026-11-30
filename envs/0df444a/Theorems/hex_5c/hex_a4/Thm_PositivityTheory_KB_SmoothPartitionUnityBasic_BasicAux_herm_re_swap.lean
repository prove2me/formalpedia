-- Prove2me | Theorems.hex_5c.hex_a4.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_BasicAux_herm_re_swap
-- name    : PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux.herm_re_swap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:20:50.761172+00:00
-- url     : https://prove2.me/theorems/5ca4ebc2-7d6c-47a3-a0c1-72265f6a80d5
-- title:
--   Basic Aux: herm re swap
-- statement:
--   The Basic Aux construction uses the herm re swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/ReNonnegPsd.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/ReNonnegPsd.lean#L16-L19

import Mathlib
import Definitions.hex_1b.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_ReNonnegPsd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux
set_option linter.unusedSectionVars false
variable {n : Type} [Fintype n] [DecidableEq n]

theorem PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux.herm_re_swap (A : Matrix n n ℂ) (hA : A.IsHermitian) (a b : n → ℂ) :
    (star b ⬝ᵥ (A *ᵥ a)).re = (star a ⬝ᵥ (A *ᵥ b)).re := by sorry
