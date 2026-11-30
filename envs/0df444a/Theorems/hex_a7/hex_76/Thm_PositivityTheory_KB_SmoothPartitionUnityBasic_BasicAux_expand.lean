-- Prove2me | Theorems.hex_a7.hex_76.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_BasicAux_expand
-- name    : PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux.expand
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:20:40.573937+00:00
-- url     : https://prove2.me/theorems/a776ca8d-8582-4055-a0a3-c548c59673c0
-- title:
--   Basic Aux: expand
-- statement:
--   The Basic Aux construction uses the expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/ReNonnegPsd.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/ReNonnegPsd.lean#L27-L32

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

theorem PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux.expand (A : Matrix n n ℂ) (u v : n → ℂ) (s : ℂ) :
    star (u + s • v) ⬝ᵥ (A *ᵥ (u + s • v)) = star u ⬝ᵥ (A *ᵥ u) + s * (star u ⬝ᵥ (A *ᵥ v)) +
      star s * (star v ⬝ᵥ (A *ᵥ u)) + star s * s * (star v ⬝ᵥ (A *ᵥ v)) := by sorry
