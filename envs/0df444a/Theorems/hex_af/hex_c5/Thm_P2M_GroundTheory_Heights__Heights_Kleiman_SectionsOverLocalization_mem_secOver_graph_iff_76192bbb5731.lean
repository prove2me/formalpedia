-- Prove2me | Theorems.hex_af.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_secOver_graph_iff_76192bbb5731
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_secOver_graph_iff_76192bbb5731
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:18:36.839043+00:00
-- url     : https://prove2.me/theorems/afc51f60-c118-5d88-9355-83a2fb871eb1
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem sec Over graph iff 76192bbb5731: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem sec Over graph if
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem sec Over graph iff 76192bbb5731 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem sec Over graph iff 76192bbb5731 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsGraphGenTwistBundleZero.lean#L195-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsGraphGenTwistBundleZero.lean#L195-L208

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_secOver_graph_iff_76192bbb5731 (x : Fin (N + 1) → Ω) (s : Fin m → Ω) (β : Unit ⊕ Unit → ℤ) (t : Ω) :
    t ∈ secOver S (graphVec x s) β ↔ ∀ i j, x i ≠ 0 → s j ≠ 0 →
      t * (x i ^ (-β (Sum.inl ())) * s j ^ (-β (Sum.inr ()))) ∈ graphRing S x s i j := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«mem_secOver_graph_iff» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_secOver_graph_iff_76192bbb5731
