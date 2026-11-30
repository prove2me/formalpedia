-- Prove2me | Theorems.hex_5c.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegreeInt_exists_dvd_monomial_08e0a25a6801
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegreeInt_exists_dvd_monomial_08e0a25a6801
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:40:22.315854+00:00
-- url     : https://prove2.me/theorems/5c3eaa86-adbd-56e7-9f3b-9699cacf2c11
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Cone Degree Int exists dvd monomial 08e0a25a6801: P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Cone Degree Int exists dvd monomial 08
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Cone Degree Int exists dvd monomial 08e0a25a6801 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Cone Degree Int exists dvd monomial 08e0a25a6801 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullConeDegreeInt.lean#L62-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullConeDegreeInt.lean#L62-L77

import Mathlib
import Definitions.hex_f3.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullConeDegreeInt
import Definitions.hex_7a.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullConeDegree
import Definitions.hex_fc.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullConeDegreeInt
import Theorems.hex_a5.hex_71.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegree_exists_dvd_monomial_9085c2c2a6c3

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
open GroundTheory.Heights₂.Heights.HilbertSamuel.PullConeDegreeInt
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
omit [DecidableEq K]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegreeInt_exists_dvd_monomial_08e0a25a6801 (N : ℕ) (hne : ∀ k, Nonempty (ι k)) (μ : (Σ k, ι k) →₀ ℕ)
    (hμ : ∀ k, N * Fintype.card (ι k) ≤ ∑ i, μ ⟨k, i⟩) (r : ℤ) :
    ∃ c : ∀ k, ι k, (∏ k, (X ⟨k, c k⟩ : MRing ι)) ^ N ∣ monomial μ r := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PullConeDegreeInt».«exists_dvd_monomial» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegreeInt_exists_dvd_monomial_08e0a25a6801
