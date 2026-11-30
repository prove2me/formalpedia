-- Prove2me | Theorems.hex_61.hex_12.Thm_PositivityTheory_KB_TwAG_transport
-- name    : PositivityTheory.KB.TwAG.transport
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:24:34.572154+00:00
-- url     : https://prove2.me/theorems/61126523-7ece-425b-98b1-3679ff611432
-- title:
--   Tw AG: transport
-- statement:
--   The Tw AG construction uses the transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/SmoothCompositionIdentity/ContDiffAtComp.lean#L150-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/SmoothCompositionIdentity/ContDiffAtComp.lean#L150-L167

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

theorem PositivityTheory.KB.TwAG.transport (A : V →L[ℝ] V) {h : V} (o : V → V [⋀^Fin q]→L[ℝ] ℝ) (hc : ContDiffAt ℝ ∞ o (A h))
    (h0 : extDeriv o (A h) = 0) (ho : ∀ᶠ x in 𝓝 h, (o (A x)).compContinuousLinearMap A = o x) :
    ContDiffAt ℝ ∞ o h ∧ extDeriv o h = 0 := by sorry
