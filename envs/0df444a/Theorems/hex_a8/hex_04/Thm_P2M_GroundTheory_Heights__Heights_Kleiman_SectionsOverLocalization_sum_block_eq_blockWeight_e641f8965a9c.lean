-- Prove2me | Theorems.hex_a8.hex_04.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_sum_block_eq_blockWeight_e641f8965a9c
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_sum_block_eq_blockWeight_e641f8965a9c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:33:15.067266+00:00
-- url     : https://prove2.me/theorems/a804c04f-fa5c-5e2d-875e-ffa5465d7425
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization sum block eq block Weight e641f8965a9c: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization sum block eq block
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization sum block eq block Weight e641f8965a9c construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization sum block eq block Weight e641f8965a9c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsMultiProjPrimeMIdealOverGraph.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsMultiProjPrimeMIdealOverGraph.lean#L17-L20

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_sum_block_eq_blockWeight_e641f8965a9c (e : (Σ k, ι k) →₀ ℕ) (k : K) :
    ∑ i, e ⟨k, i⟩ = Finsupp.weight (NumbersDVR.blockWeight ι) e k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«sum_block_eq_blockWeight» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_sum_block_eq_blockWeight_e641f8965a9c
