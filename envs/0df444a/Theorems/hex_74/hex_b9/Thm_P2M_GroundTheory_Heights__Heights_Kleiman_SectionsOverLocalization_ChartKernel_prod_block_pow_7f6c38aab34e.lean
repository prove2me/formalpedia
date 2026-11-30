-- Prove2me | Theorems.hex_74.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ChartKernel_prod_block_pow_7f6c38aab34e
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ChartKernel_prod_block_pow_7f6c38aab34e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:09:32.788132+00:00
-- url     : https://prove2.me/theorems/74b9f9af-2a66-53ff-ae2b-0114aa160497
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Chart Kernel prod block pow 7f6c38aab34e: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Chart Kernel pro
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Chart Kernel prod block pow 7f6c38aab34e construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Chart Kernel prod block pow 7f6c38aab34e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/BlockDegLeTotalDegree.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/BlockDegLeTotalDegree.lean#L18-L22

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ChartKernel_prod_block_pow_7f6c38aab34e {R : Type} [CommMonoid R] (e : (Σ k, ι k) →₀ ℕ) (v : K → R) :
    (e.prod fun p n => v p.1 ^ n) = ∏ k, v k ^ blockDeg e k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«ChartKernel».«prod_block_pow» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ChartKernel_prod_block_pow_7f6c38aab34e
