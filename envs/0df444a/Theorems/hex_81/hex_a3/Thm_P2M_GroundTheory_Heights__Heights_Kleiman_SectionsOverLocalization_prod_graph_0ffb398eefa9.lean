-- Prove2me | Theorems.hex_81.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_graph_0ffb398eefa9
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_graph_0ffb398eefa9
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:18:47.37739+00:00
-- url     : https://prove2.me/theorems/81a33871-eacb-5c61-a85c-40927d76257b
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization prod graph 0ffb398eefa9: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization prod graph 0ffb398eefa9
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization prod graph 0ffb398eefa9 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization prod graph 0ffb398eefa9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsGraphGenTwistBundleZero.lean#L190-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsGraphGenTwistBundleZero.lean#L190-L193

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_graph_0ffb398eefa9 (x : Fin (N + 1) → Ω) (s : Fin m → Ω) (β : Unit ⊕ Unit → ℤ) (i : Fin (N + 1)) (j : Fin m) :
    ∏ k, graphVec x s ⟨k, graphChart i j k⟩ ^ (-β k) = x i ^ (-β (Sum.inl ())) * s j ^ (-β (Sum.inr ())) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«prod_graph» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_graph_0ffb398eefa9
