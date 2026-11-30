-- Prove2me | Theorems.hex_d2.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_scalar_mul_mem_chartRingOver_2f36d9c4865a
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_scalar_mul_mem_chartRingOver_2f36d9c4865a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:35:12.467752+00:00
-- url     : https://prove2.me/theorems/d2a1892c-04c9-5521-8e89-334c711c975c
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists scalar mul mem chart Ring Over 2f36d9c4865a: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists scalar mul mem chart Ring Over 2f36d9c4865a construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists scalar mul mem chart Ring Over 2f36d9c4865a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsScalarMulMemChartRingOver.lean#L16-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsScalarMulMemChartRingOver.lean#L16-L51

import Mathlib
import Definitions.hex_b5.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreRest
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_7e.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ZpowMemSubringOfInvMem
import Definitions.hex_3b.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsScalarMulMemChartRingOver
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
variable {S : Type} [CommRing S] {F : Type} [Field F] [Algebra S F] {Ω : Type} [Field Ω] [Algebra S Ω]
  [Algebra F Ω] [IsScalarTower S F Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_scalar_mul_mem_chartRingOver_2f36d9c4865a [IsDomain S] [IsFractionRing S F] {N : ℕ} (x : Fin (N + 1) → Ω)
    (c : Unit → Fin (N + 1)) {b : Ω} (hb : b ∈ chartRingOver F (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) c) :
    ∃ s : S, algebraMap S Ω s ≠ 0 ∧ algebraMap S Ω s * b ∈ chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«exists_scalar_mul_mem_chartRingOver» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_scalar_mul_mem_chartRingOver_2f36d9c4865a
