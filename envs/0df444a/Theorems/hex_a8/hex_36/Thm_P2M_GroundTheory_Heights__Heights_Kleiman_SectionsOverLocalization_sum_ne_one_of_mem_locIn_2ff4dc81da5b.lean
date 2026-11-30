-- Prove2me | Theorems.hex_a8.hex_36.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_sum_ne_one_of_mem_locIn_2ff4dc81da5b
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_sum_ne_one_of_mem_locIn_2ff4dc81da5b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:37:00.307162+00:00
-- url     : https://prove2.me/theorems/a83697e1-d785-51b0-9d95-f1f132ca71fb
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization sum ne one of mem loc In 2ff4dc81da5b: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization sum ne one of mem l
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization sum ne one of mem loc In 2ff4dc81da5b construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization sum ne one of mem loc In 2ff4dc81da5b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PChartSecGen.lean#L35-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PChartSecGen.lean#L35-L52

import Mathlib
import Definitions.hex_2c.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PBundlePair
import Definitions.hex_ba.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockBase
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_b8.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PChartSecGen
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_sum_ne_one_of_mem_locIn_2ff4dc81da5b (A : Subalgebra S Ω) (p : Ideal A) [hp : p.IsPrime] {n : ℕ}
    (ζ : Fin n → Ω) (hζ : ∀ j, ζ j ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn A p) (g : Fin n → A) (hg : ∀ j, g j ∈ p) :
    ∑ j, ζ j * (g j : Ω) ≠ 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«sum_ne_one_of_mem_locIn» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_sum_ne_one_of_mem_locIn_2ff4dc81da5b
