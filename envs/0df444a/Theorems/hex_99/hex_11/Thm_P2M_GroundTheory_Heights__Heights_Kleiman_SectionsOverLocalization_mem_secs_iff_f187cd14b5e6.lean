-- Prove2me | Theorems.hex_99.hex_11.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_secs_iff_f187cd14b5e6
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_secs_iff_f187cd14b5e6
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:18:46.463349+00:00
-- url     : https://prove2.me/theorems/9911a419-a2eb-54d1-bbc2-b1c47e8951c2
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem secs iff f187cd14b5e6: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem secs iff f187cd14b5e6
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem secs iff f187cd14b5e6 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem secs iff f187cd14b5e6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsGraphGenTwistBundleZero.lean#L219-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsGraphGenTwistBundleZero.lean#L219-L228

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
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N m : ℕ} {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_secs_iff_f187cd14b5e6 (F : Kleiman.SubSystem S x Ω) (t : Ω) :
    t ∈ F.secs ↔ ∀ i (hi : x i ≠ 0), t ∈ F.sub (Kleiman.singleChart hi) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«mem_secs_iff» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_secs_iff_f187cd14b5e6
