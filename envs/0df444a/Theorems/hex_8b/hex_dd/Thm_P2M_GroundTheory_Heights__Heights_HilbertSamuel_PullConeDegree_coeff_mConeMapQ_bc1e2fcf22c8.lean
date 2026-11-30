-- Prove2me | Theorems.hex_8b.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegree_coeff_mConeMapQ_bc1e2fcf22c8
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegree_coeff_mConeMapQ_bc1e2fcf22c8
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:40:32.835941+00:00
-- url     : https://prove2.me/theorems/8bdda3e7-9e75-44d0-9811-cbb14cd394fa
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Cone Degree coeff m Cone Map Q bc1e2fcf22c8: P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Cone Degree coeff m Cone Map Q bc1e2fcf22c8
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Cone Degree coeff m Cone Map Q bc1e2fcf22c8 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Cone Degree coeff m Cone Map Q bc1e2fcf22c8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullConeDegree.lean#L42-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullConeDegree.lean#L42-L53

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegree_coeff_mConeMapQ_bc1e2fcf22c8 (y : (Σ k, ι k) → Ω) (f : MvPolynomial (Σ k, ι k) ℚ) (n : K → ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm n) (mConeMapQ y f) =
      aeval y (weightedHomogeneousComponent (NumbersDVR.blockWeight ι) n f) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PullConeDegree».«coeff_mConeMapQ» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegree_coeff_mConeMapQ_bc1e2fcf22c8
