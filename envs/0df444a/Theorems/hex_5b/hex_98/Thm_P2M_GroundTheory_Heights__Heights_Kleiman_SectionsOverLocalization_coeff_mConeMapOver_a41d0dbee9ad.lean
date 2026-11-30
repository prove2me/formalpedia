-- Prove2me | Theorems.hex_5b.hex_98.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_coeff_mConeMapOver_a41d0dbee9ad
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_coeff_mConeMapOver_a41d0dbee9ad
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:33:14.44436+00:00
-- url     : https://prove2.me/theorems/5b98dc65-11db-5289-8700-7016a6bcdb6b
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization coeff m Cone Map Over a41d0dbee9ad: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization coeff m Cone Map Over
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization coeff m Cone Map Over a41d0dbee9ad construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization coeff m Cone Map Over a41d0dbee9ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsMultiProjPrimeMIdealOverGraph.lean#L44-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsMultiProjPrimeMIdealOverGraph.lean#L44-L67

import Mathlib
import Definitions.hex_bf.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsGraphGenTwistBundleZero
import Definitions.hex_d1.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsMultiProjPrimeMIdealOverGraph
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mConeMapOver mIdealOver)
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_coeff_mConeMapOver_a41d0dbee9ad (y : (Σ k, ι k) → Ω) (b : K → ℕ) (f : MvPolynomial (Σ k, ι k) S) :
    coeff (Finsupp.equivFunOnFinite.symm b) (mConeMapOver S y f) =
      aeval y (weightedHomogeneousComponent (NumbersDVR.blockWeight ι) b f) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«coeff_mConeMapOver» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_coeff_mConeMapOver_a41d0dbee9ad
