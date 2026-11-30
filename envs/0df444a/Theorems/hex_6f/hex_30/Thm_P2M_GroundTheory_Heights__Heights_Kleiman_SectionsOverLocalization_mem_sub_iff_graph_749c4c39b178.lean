-- Prove2me | Theorems.hex_6f.hex_30.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_sub_iff_graph_749c4c39b178
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_sub_iff_graph_749c4c39b178
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:18:49.951801+00:00
-- url     : https://prove2.me/theorems/6f3011cd-b3ce-5e6d-9fa8-c3c0eeee50db
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem sub iff graph 749c4c39b178: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem sub iff graph 749c4c39
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem sub iff graph 749c4c39b178 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem sub iff graph 749c4c39b178 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsGraphGenTwistBundleZero.lean#L230-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsGraphGenTwistBundleZero.lean#L230-L291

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_sub_iff_graph_749c4c39b178 (Q : Kleiman.LineBundle S x) (n : ℤ) (s : Fin m → Ω)
    (hgen : IsGraphGen Q n s)
    {i : Fin (N + 1)} (hi : x i ≠ 0) (t : Ω) :
    t ∈ Q.sub (Kleiman.singleChart hi) ↔
      ∀ j, s j ≠ 0 → t * (x i ^ n * (s j)⁻¹) ∈ graphRing S x s i j := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«mem_sub_iff_graph» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_sub_iff_graph_749c4c39b178
