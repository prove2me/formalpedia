-- Prove2me | Theorems.hex_ba.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_aeval_mul_block_f05544e8d7c4
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_aeval_mul_block_f05544e8d7c4
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:51:31.844148+00:00
-- url     : https://prove2.me/theorems/bab3193c-b4ff-5dee-b645-ed442d7c37c0
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization aeval mul block f05544e8d7c4: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization aeval mul block f05544e8d7c4
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization aeval mul block f05544e8d7c4 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization aeval mul block f05544e8d7c4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MemMIdealOverIff.lean#L18-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MemMIdealOverIff.lean#L18-L31

import Mathlib
import Definitions.hex_5a.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerSide
import Definitions.hex_ae.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPrimeFiltrationPoint
import Definitions.hex_d3.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemMIdealOverIff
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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_aeval_mul_block_f05544e8d7c4 (v : (Σ k, ι k) → Ω) (c : K → Ω) (b : K → ℕ) (g : MvPolynomial (Σ k, ι k) S)
    (hg : IsWeightedHomogeneous (NumbersDVR.blockWeight ι) g b) :
    aeval (fun p => v p * c p.1) g = aeval v g * ∏ k, c k ^ b k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«aeval_mul_block» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_aeval_mul_block_f05544e8d7c4
