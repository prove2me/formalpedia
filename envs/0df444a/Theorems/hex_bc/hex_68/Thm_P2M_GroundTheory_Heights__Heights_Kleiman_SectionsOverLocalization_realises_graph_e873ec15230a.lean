-- Prove2me | Theorems.hex_bc.hex_68.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_realises_graph_e873ec15230a
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_realises_graph_e873ec15230a
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:29:45.447445+00:00
-- url     : https://prove2.me/theorems/bc68de0a-edfa-56df-af81-4ada3d47f83c
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization realises graph e873ec15230a: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization realises graph e873ec15230a
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization realises graph e873ec15230a construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization realises graph e873ec15230a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SecsTwistSysPtX.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/SecsTwistSysPtX.lean#L22-L24

import Mathlib
import Definitions.hex_bf.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsGraphGenTwistBundleZero
import Definitions.hex_79.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SecsTwistSysPtX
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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_realises_graph_e873ec15230a (Q : Kleiman.LineBundle S x) (n : ℤ) (s : Fin m → Ω) (hgen : IsGraphGen Q n s) :
    BundleRealises (graphVec x s) baseBlock Q (graphDeg n) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«realises_graph» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_realises_graph_e873ec15230a
