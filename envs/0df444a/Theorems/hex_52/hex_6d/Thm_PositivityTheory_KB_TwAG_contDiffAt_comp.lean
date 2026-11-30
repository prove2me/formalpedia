-- Prove2me | Theorems.hex_52.hex_6d.Thm_PositivityTheory_KB_TwAG_contDiffAt_comp
-- name    : PositivityTheory.KB.TwAG.contDiffAt_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:32:48.622828+00:00
-- url     : https://prove2.me/theorems/526d580a-ff0e-43b9-8d67-3078267f1fde
-- title:
--   Tw AG: cont Diff At comp
-- statement:
--   The Tw AG construction uses the cont Diff At comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/SmoothCompositionIdentity/ContDiffAtComp.lean#L18-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/SmoothCompositionIdentity/ContDiffAtComp.lean#L18-L48

import Mathlib
import Definitions.hex_b7.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BasicForm
import Definitions.hex_3f.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SmoothCompositionIdentity_ContDiffAtComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology ContinuousAlternatingMap
open scoped ContDiff
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.TwAG
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {q : ℕ}

theorem PositivityTheory.KB.TwAG.contDiffAt_comp {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {α : X → V [⋀^Fin q]→L[ℝ] ℝ}
    {A : X → V →L[ℝ] V} {x : X} (β : V [⋀^Fin q]→L[ℝ] ℝ) (hA : ContDiffAt ℝ ∞ A x) :
    ContDiffAt ℝ ∞ (fun y => β.compContinuousLinearMap (A y)) x := by sorry
