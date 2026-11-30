-- Prove2me | Theorems.hex_99.hex_dd.Thm_PositivityTheory_KB_TwAG_core
-- name    : PositivityTheory.KB.TwAG.core
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:24:34.155066+00:00
-- url     : https://prove2.me/theorems/99dd1310-877e-4e1d-bb1e-7ea56a6824ea
-- title:
--   Tw AG: core
-- statement:
--   The Tw AG construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/SmoothCompositionIdentity/ContDiffAtComp.lean#L50-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/SmoothCompositionIdentity/ContDiffAtComp.lean#L50-L148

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

theorem PositivityTheory.KB.TwAG.core (B : V →L[ℝ] V →L[ℝ] V →L[ℝ] V) (e : V) (h1 : B e e = 1)
    (hsym : ∀ x y, B e x y + B x e y = B e y x + B y e x) (he : ∀ y, B e y e + B y e e = (2 : ℝ) • y)
    (o : V → V [⋀^Fin q]→L[ℝ] ℝ) (ho : ∀ᶠ x in 𝓝 e, (o (B x x e)).compContinuousLinearMap (B x x) = o e) :
    ContDiffAt ℝ ∞ o e ∧ extDeriv o e = 0 := by sorry
