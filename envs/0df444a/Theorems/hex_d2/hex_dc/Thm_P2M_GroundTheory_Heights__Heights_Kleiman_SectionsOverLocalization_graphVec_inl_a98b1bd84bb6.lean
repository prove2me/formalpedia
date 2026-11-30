-- Prove2me | Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:18:35.605661+00:00
-- url     : https://prove2.me/theorems/d2dca4e0-0d6a-5431-97df-fe916d97402c
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization graph Vec inl a98b1bd84bb6: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization graph Vec inl a98b1bd84bb6
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization graph Vec inl a98b1bd84bb6 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization graph Vec inl a98b1bd84bb6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsGraphGenTwistBundleZero.lean#L142-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsGraphGenTwistBundleZero.lean#L142-L143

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6 (x : Fin (N + 1) → Ω) (s : Fin m → Ω) (a : Fin (N + 1)) :
    graphVec x s ⟨Sum.inl (), a⟩ = x a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«graphVec_inl» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6

attribute [defeq] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
