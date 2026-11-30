-- Prove2me | Theorems.hex_cf.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ChartKernel_mConeMapOver_homog_a3055f95e4c1
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ChartKernel_mConeMapOver_homog_a3055f95e4c1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:35:50.088505+00:00
-- url     : https://prove2.me/theorems/cfb8f0f2-da7c-44cc-896c-fb5372c4c8e6
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Chart Kernel m Cone Map Over homog a3055f95e4c1: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Chart Ker
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Chart Kernel m Cone Map Over homog a3055f95e4c1 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Chart Kernel m Cone Map Over homog a3055f95e4c1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/BlockDegLeTotalDegree.lean#L47-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/BlockDegLeTotalDegree.lean#L47-L58

import Mathlib
import Definitions.hex_97.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerFurther
import Definitions.hex_5a.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_BlockDegLeTotalDegree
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
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.ChartKernel
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type}
variable {Ω : Type} [Field Ω] [Algebra S Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ChartKernel_mConeMapOver_homog_a3055f95e4c1 (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) {D : ℕ} {g : MvPolynomial (Σ k, ι k) S}
    (hD : ∀ e ∈ g.support, ∀ k, blockDeg e k ≤ D) :
    mConeMapOver S y (homog c D g) = C (aeval y (homog c D g)) * ∏ k, X k ^ D := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«ChartKernel».«mConeMapOver_homog» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ChartKernel_mConeMapOver_homog_a3055f95e4c1
