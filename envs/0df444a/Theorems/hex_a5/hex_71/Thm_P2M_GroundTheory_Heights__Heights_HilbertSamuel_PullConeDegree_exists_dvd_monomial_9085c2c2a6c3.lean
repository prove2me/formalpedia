-- Prove2me | Theorems.hex_a5.hex_71.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegree_exists_dvd_monomial_9085c2c2a6c3
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegree_exists_dvd_monomial_9085c2c2a6c3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:06:20.953136+00:00
-- url     : https://prove2.me/theorems/a5711763-b0d5-5588-9624-937f5180c14f
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Cone Degree exists dvd monomial 9085c2c2a6c3: P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Cone Degree exists dvd monomial 9085c2c2a6
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Cone Degree exists dvd monomial 9085c2c2a6c3 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Cone Degree exists dvd monomial 9085c2c2a6c3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullConeDegree.lean#L57-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullConeDegree.lean#L57-L72

import Mathlib
import Definitions.hex_55.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullConeDegree
import Definitions.hex_ae.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageHilb
import Definitions.hex_7a.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullConeDegree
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial BlockImageHilb
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PullConeDegree
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  [CharZero Ω]
omit [DecidableEq K] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegree_exists_dvd_monomial_9085c2c2a6c3 (N : ℕ) (hne : ∀ k, Nonempty (ι k)) (μ : (Σ k, ι k) →₀ ℕ)
    (hμ : ∀ k, N * Fintype.card (ι k) ≤ ∑ i, μ ⟨k, i⟩) (r : ℚ) :
    ∃ c : ∀ k, ι k, (∏ k, (X ⟨k, c k⟩ : MvPolynomial (Σ k, ι k) ℚ)) ^ N ∣ monomial μ r := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PullConeDegree».«exists_dvd_monomial» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegree_exists_dvd_monomial_9085c2c2a6c3
