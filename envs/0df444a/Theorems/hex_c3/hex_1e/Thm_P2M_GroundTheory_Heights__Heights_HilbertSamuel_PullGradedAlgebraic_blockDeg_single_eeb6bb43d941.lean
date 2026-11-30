-- Prove2me | Theorems.hex_c3.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullGradedAlgebraic_blockDeg_single_eeb6bb43d941
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullGradedAlgebraic_blockDeg_single_eeb6bb43d941
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:03:43.46013+00:00
-- url     : https://prove2.me/theorems/c31e8f06-bf16-5df6-b77b-1b8cfd9b851b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Graded Algebraic block Deg single eeb6bb43d941: P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Graded Algebraic block Deg single eeb6bb
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Graded Algebraic block Deg single eeb6bb43d941 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Graded Algebraic block Deg single eeb6bb43d941 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullGradedAlgebraic.lean#L26-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullGradedAlgebraic.lean#L26-L44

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullGradedAlgebraic_blockDeg_single_eeb6bb43d941 [DecidableEq K] (s : Σ k, ι k) (a : ℕ) (k' : K) :
    blockDeg (Finsupp.single s a) k' = if k' = s.1 then a else 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PullGradedAlgebraic».«blockDeg_single» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullGradedAlgebraic_blockDeg_single_eeb6bb43d941
