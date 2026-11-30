-- Prove2me | Theorems.hex_a1.hex_78.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullGradedAlgebraic_le_of_blockDeg_2dc3d609d8e8
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullGradedAlgebraic_le_of_blockDeg_2dc3d609d8e8
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:39:52.164662+00:00
-- url     : https://prove2.me/theorems/a178961e-8c02-5505-9b00-21d208f94516
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Graded Algebraic le of block Deg 2dc3d609d8e8: P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Graded Algebraic le of block Deg 2dc3d609
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Graded Algebraic le of block Deg 2dc3d609d8e8 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Graded Algebraic le of block Deg 2dc3d609d8e8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullGradedAlgebraic.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullGradedAlgebraic.lean#L53-L56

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullGradedAlgebraic_le_of_blockDeg_2dc3d609d8e8 {m : (Σ k, ι k) →₀ ℕ} {b : K → ℕ} (h : ∀ k, blockDeg m k = b k)
    (v : Σ k, ι k) : m v ≤ b v.1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PullGradedAlgebraic».«le_of_blockDeg» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullGradedAlgebraic_le_of_blockDeg_2dc3d609d8e8
