-- Prove2me | Theorems.hex_a6.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDDeg_face_subset_306c8b816dc9
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDDeg_face_subset_306c8b816dc9
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:29:12.006474+00:00
-- url     : https://prove2.me/theorems/a62e22fa-5b1d-585e-9b77-925dce4b41f9
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KHCech DDeg face subset 306c8b816dc9: P2 M Ground Theory Heights  Heights Kleiman KHCech DDeg face subset 306c8b816dc9
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KHCech DDeg face subset 306c8b816dc9 construction uses the P2 M Ground Theory Heights  Heights Kleiman KHCech DDeg face subset 306c8b816dc9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechDDeg.lean#L28-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHCechDDeg.lean#L28-L35

import Mathlib
import Definitions.hex_fa.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHTheoremSAux
import Definitions.hex_af.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechDDeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.Kleiman.KHCechDDeg
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)]
  [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDDeg_face_subset_306c8b816dc9 {K : Type} [DecidableEq K] {ι : K → Type} [∀ k, DecidableEq (ι k)]
    (I : ∀ k, Finset (ι k)) (k : K) (i : ι k) (l : K) :
    Function.update I k ((I k).erase i) l ⊆ I l := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KHCechDDeg».«face_subset» := P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDDeg_face_subset_306c8b816dc9
