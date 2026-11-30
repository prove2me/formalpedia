-- Prove2me | Theorems.hex_90.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mConeMapOver_eq_of_block_9788369aa781
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mConeMapOver_eq_of_block_9788369aa781
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:33:16.844561+00:00
-- url     : https://prove2.me/theorems/903e0623-f105-58f6-9a1d-d6f706b5817f
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization m Cone Map Over eq of block 9788369aa781: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization m Cone Map Over
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization m Cone Map Over eq of block 9788369aa781 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization m Cone Map Over eq of block 9788369aa781 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsMultiProjPrimeMIdealOverGraph.lean#L24-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsMultiProjPrimeMIdealOverGraph.lean#L24-L42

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
omit [DecidableEq K]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mConeMapOver_eq_of_block_9788369aa781 (y : (Σ k, ι k) → Ω) {f : MvPolynomial (Σ k, ι k) S} {d : K → ℕ}
    (hf : ∀ e ∈ f.support, ∀ k, ∑ i, e ⟨k, i⟩ = d k) :
    mConeMapOver S y f = MvPolynomial.C (aeval y f) * ∏ k, MvPolynomial.X k ^ d k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«mConeMapOver_eq_of_block» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mConeMapOver_eq_of_block_9788369aa781
