-- Prove2me | Theorems.hex_52.hex_52.Thm_GroundTheory_Automorphic_Sobolev_isVanishingOn_prinOp_add_sub
-- name    : GroundTheory.Automorphic.Sobolev.isVanishingOn_prinOp_add_sub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:19:58.859677+00:00
-- url     : https://prove2.me/theorems/525262b2-9f5b-44a8-8fef-e1503a1207a2
-- title:
--   Sobolev: is Vanishing On prin Op add sub
-- statement:
--   The Sobolev construction uses the is Vanishing On prin Op add sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticLocalRegularity.lean#L101-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticLocalRegularity.lean#L101-L134

import Mathlib
import Definitions.hex_7a.hex_e0.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocal
import Definitions.hex_03.hex_11.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocalRegularity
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

theorem GroundTheory.Automorphic.Sobolev.isVanishingOn_prinOp_add_sub {m n : ℕ} (a : Fin n → 𝓢(E, ℂ)) (w : Fin n → Fin m → E)
    (N : 𝓢'(E, ℂ) →L[ℂ] 𝓢'(E, ℂ)) (x₀ : E) {δ : ℝ} (hδ : 0 < δ) (u : 𝓢'(E, ℂ)) :
    Distribution.IsVanishingOn ((prinOp a w + N) u - (P0 a w x₀ u + locM a w N x₀ hδ u))
      (Metric.ball x₀ δ) := by sorry
