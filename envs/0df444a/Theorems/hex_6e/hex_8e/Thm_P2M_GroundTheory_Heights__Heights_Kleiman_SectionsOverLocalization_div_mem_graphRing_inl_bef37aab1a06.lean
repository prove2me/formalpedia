-- Prove2me | Theorems.hex_6e.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_div_mem_graphRing_inl_bef37aab1a06
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_div_mem_graphRing_inl_bef37aab1a06
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:22:00.910142+00:00
-- url     : https://prove2.me/theorems/6e8e8c1c-d481-44bf-ad84-9e37940f8b66
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization div mem graph Ring inl bef37aab1a06: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization div mem graph Ring in
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization div mem graph Ring inl bef37aab1a06 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization div mem graph Ring inl bef37aab1a06 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsGraphGenTwistBundleZero.lean#L167-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsGraphGenTwistBundleZero.lean#L167-L169

import Mathlib
import Definitions.hex_2e.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AlgebraMapMemChartRingLine
import Definitions.hex_4d.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_EqZeroOrIsHomogeneousOfMemPolyPiece
import Definitions.hex_2a.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldSubalgebraSelf
import Definitions.hex_bf.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsGraphGenTwistBundleZero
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {Ω : Type} {N m : ℕ}
variable (S : Type) [CommRing S] [Field Ω] [Algebra S Ω]
variable {S}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_div_mem_graphRing_inl_bef37aab1a06 (x : Fin (N + 1) → Ω) (s : Fin m → Ω) (i a : Fin (N + 1)) (j : Fin m) :
    x a / x i ∈ graphRing S x s i j := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«div_mem_graphRing_inl» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_div_mem_graphRing_inl_bef37aab1a06
