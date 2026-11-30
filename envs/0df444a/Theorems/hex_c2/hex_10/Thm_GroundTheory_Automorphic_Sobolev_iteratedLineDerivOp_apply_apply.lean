-- Prove2me | Theorems.hex_c2.hex_10.Thm_GroundTheory_Automorphic_Sobolev_iteratedLineDerivOp_apply_apply
-- name    : GroundTheory.Automorphic.Sobolev.iteratedLineDerivOp_apply_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:39:56.889142+00:00
-- url     : https://prove2.me/theorems/c2106830-e443-435b-913a-c44fe214eeac
-- title:
--   Sobolev: iterated Line Deriv Op apply apply
-- statement:
--   The Sobolev construction uses the iterated Line Deriv Op apply apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticDiffOp.lean#L18-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticDiffOp.lean#L18-L29

import Mathlib
import Definitions.hex_bf.hex_dd.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticSmooth
import Definitions.hex_82.hex_e9.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticDiffOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem GroundTheory.Automorphic.Sobolev.iteratedLineDerivOp_apply_apply {k : ℕ} (w : Fin k → E) (u : 𝓢'(E, ℂ)) (φ : 𝓢(E, ℂ)) :
    (∂^{w} u) φ = (-1 : ℂ) ^ k * u (∂^{w ∘ Fin.rev} φ) := by sorry
