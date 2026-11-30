-- Prove2me | Theorems.hex_82.hex_56.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_common_denom_locIn_9078e1fe0280
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_common_denom_locIn_9078e1fe0280
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:21:05.125182+00:00
-- url     : https://prove2.me/theorems/82562580-86f0-5c43-a8bd-fea4459adea6
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists common denom loc In 9078e1fe0280: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists common den
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists common denom loc In 9078e1fe0280 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists common denom loc In 9078e1fe0280 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PChartSecGen.lean#L18-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PChartSecGen.lean#L18-L33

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_common_denom_locIn_9078e1fe0280 (A : Subalgebra S Ω) (p : Ideal A) [hp : p.IsPrime] {ι' : Type*}
    [Fintype ι'] (ζ : ι' → Ω) (hζ : ∀ j, ζ j ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn A p) :
    ∃ b : A, b ∉ p ∧ ∀ j, (b : Ω) * ζ j ∈ A := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«exists_common_denom_locIn» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_common_denom_locIn_9078e1fe0280
