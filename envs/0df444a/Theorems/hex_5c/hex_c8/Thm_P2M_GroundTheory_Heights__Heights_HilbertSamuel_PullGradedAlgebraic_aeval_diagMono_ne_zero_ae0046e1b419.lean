-- Prove2me | Theorems.hex_5c.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullGradedAlgebraic_aeval_diagMono_ne_zero_ae0046e1b419
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullGradedAlgebraic_aeval_diagMono_ne_zero_ae0046e1b419
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:38:27.94957+00:00
-- url     : https://prove2.me/theorems/5cc87734-99a7-5f27-bd5e-42108afe07e0
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Graded Algebraic aeval diag Mono ne zero ae0046e1b419: P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Graded Algebraic aeval diag Mono
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Graded Algebraic aeval diag Mono ne zero ae0046e1b419 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Graded Algebraic aeval diag Mono ne zero ae0046e1b419 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullGradedAlgebraic.lean#L69-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullGradedAlgebraic.lean#L69-L75

import Mathlib
import Definitions.hex_b3.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullGradedAlgebraic
import Definitions.hex_a4.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullGradedAlgebraic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PullGradedAlgebraic
variable {K : Type} {ι : K → Type} [∀ k, Fintype (ι k)]
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullGradedAlgebraic_aeval_diagMono_ne_zero_ae0046e1b419 [Fintype K] {Ω : Type} [Field Ω] [CharZero Ω] (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k)
    (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (b : K → ℕ) : aeval y (monomial (diagMono c b) (1 : ℚ)) ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PullGradedAlgebraic».«aeval_diagMono_ne_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullGradedAlgebraic_aeval_diagMono_ne_zero_ae0046e1b419
