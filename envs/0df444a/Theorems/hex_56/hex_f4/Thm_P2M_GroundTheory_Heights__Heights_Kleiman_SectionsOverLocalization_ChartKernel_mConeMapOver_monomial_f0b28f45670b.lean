-- Prove2me | Theorems.hex_56.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ChartKernel_mConeMapOver_monomial_f0b28f45670b
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ChartKernel_mConeMapOver_monomial_f0b28f45670b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:31:40.006611+00:00
-- url     : https://prove2.me/theorems/56f409b0-be7c-58d8-a7ab-f08d0e752fb5
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Chart Kernel m Cone Map Over monomial f0b28f45670b: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Chart
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Chart Kernel m Cone Map Over monomial f0b28f45670b construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Chart Kernel m Cone Map Over monomial f0b28f45670b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/BlockDegLeTotalDegree.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/BlockDegLeTotalDegree.lean#L40-L45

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ChartKernel_mConeMapOver_monomial_f0b28f45670b (y : (Σ k, ι k) → Ω) (e : (Σ k, ι k) →₀ ℕ) (a : S) :
    mConeMapOver S y (monomial e a) = C (aeval y (monomial e a)) * ∏ k, X k ^ blockDeg e k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«ChartKernel».«mConeMapOver_monomial» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ChartKernel_mConeMapOver_monomial_f0b28f45670b
