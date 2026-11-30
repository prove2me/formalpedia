-- Prove2me | Theorems.hex_85.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_div_mem_graphRing_inr_c9ec6578aa00
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_div_mem_graphRing_inr_c9ec6578aa00
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:18:45.031897+00:00
-- url     : https://prove2.me/theorems/85d06267-55ad-5643-8ec5-62f69d22072d
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization div mem graph Ring inr c9ec6578aa00: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization div mem graph Ring in
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization div mem graph Ring inr c9ec6578aa00 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization div mem graph Ring inr c9ec6578aa00 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsGraphGenTwistBundleZero.lean#L171-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsGraphGenTwistBundleZero.lean#L171-L173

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_div_mem_graphRing_inr_c9ec6578aa00 (x : Fin (N + 1) → Ω) (s : Fin m → Ω) (i : Fin (N + 1)) (j b : Fin m) :
    s b / s j ∈ graphRing S x s i j := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«div_mem_graphRing_inr» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_div_mem_graphRing_inr_c9ec6578aa00
