-- Prove2me | Theorems.hex_89.hex_23.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_form_div_of_mem_chartRing_06d39befba13
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_form_div_of_mem_chartRing_06d39befba13
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:33:34.369888+00:00
-- url     : https://prove2.me/theorems/8923ca94-ba82-588a-8b90-53228a46062b
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists form div of mem chart Ring 06d39befba13: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists for
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists form div of mem chart Ring 06d39befba13 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists form div of mem chart Ring 06d39befba13 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsFormDivOfMemChartRing.lean#L13-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsFormDivOfMemChartRing.lean#L13-L26

import Mathlib
import Definitions.hex_0e.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_XNotMemMIdealOver
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_0d.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsFormDivOfMemChartRing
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mConeMapOver mIdealOver chartRingOver)
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_form_div_of_mem_chartRing_06d39befba13 {k : Type} [Field k] {N : ℕ} {Ω : Type} [Field Ω] [Algebra k Ω]
    {x : Fin (N + 1) → Ω} {i : Fin (N + 1)} (hi : x i ≠ 0) {a : Ω}
    (ha : a ∈ Kleiman.chartRing k x (Kleiman.singleChart hi)) :
    ∃ (e : ℕ) (f : Kleiman.Poly k N), f.IsHomogeneous e ∧ a = aeval x f / x i ^ e := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«exists_form_div_of_mem_chartRing» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_form_div_of_mem_chartRing_06d39befba13
