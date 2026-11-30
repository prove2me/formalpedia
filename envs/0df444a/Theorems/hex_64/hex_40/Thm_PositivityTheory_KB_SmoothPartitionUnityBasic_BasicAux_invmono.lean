-- Prove2me | Theorems.hex_64.hex_40.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_BasicAux_invmono
-- name    : PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux.invmono
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:24:30.29445+00:00
-- url     : https://prove2.me/theorems/64408974-36bd-4773-ab04-02c84ec2d219
-- title:
--   Basic Aux: invmono
-- statement:
--   The Basic Aux construction uses the invmono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/ReNonnegPsd.lean#L88-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/ReNonnegPsd.lean#L88-L115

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

theorem PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux.invmono (A B : Matrix n n ℂ) (hA : A.PosDef) (hB : B.PosDef) (c : ℝ) (hc : 0 < c)
    (hle : ∀ x : n → ℂ, c * (star x ⬝ᵥ (A *ᵥ x)).re ≤ (star x ⬝ᵥ (B *ᵥ x)).re) (u : n → ℂ) :
    c * (star u ⬝ᵥ (B⁻¹ *ᵥ u)).re ≤ (star u ⬝ᵥ (A⁻¹ *ᵥ u)).re := by sorry
