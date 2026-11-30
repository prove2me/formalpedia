-- Prove2me | Theorems.hex_57.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_term_gt_43f2bfd5aea1
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_term_gt_43f2bfd5aea1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:30:57.343123+00:00
-- url     : https://prove2.me/theorems/572bde33-8d3c-5578-8ea3-26239d435026
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Const Vanish term gt 43f2bfd5aea1: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Const Vanish
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Const Vanish term gt 43f2bfd5aea1 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Const Vanish term gt 43f2bfd5aea1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CechConstVanish.lean#L431-L456
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CechConstVanish.lean#L431-L456

import Mathlib
import Definitions.hex_2a.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ConstVanishHypSegment
import Definitions.hex_98.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CechConstVanish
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (Cell faceSign)
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.CechConstVanish
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, LinearOrder (ι k)]
  {V : Type} [AddCommGroup V]
variable (z : Cell K ι 1 → V) {G : ∀ k, Finset (ι k)}
  (hz : ∀ I : Cell K ι 2, (∀ k, I.1 k ⊆ G k) → constD K ι V 1 z I = 0)
  {e a : ∀ k, ι k} (he : ∀ l, e l ∈ G l) (ha : ∀ l, a l ∈ G l) {k : K} {u v : ι k} (hu : u ∈ G k) (hv : v ∈ G k)
include hz he ha hu hv

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_term_gt_43f2bfd5aea1 {m : K} (hkm : k < m) :
    oz z (mix e (Function.update a k v) (Finset.univ.filter (· < m))) m (e m) (Function.update a k v m) -
      oz z (mix e (Function.update a k u) (Finset.univ.filter (· < m))) m (e m) (Function.update a k u m) =
      gpath z e a k u v (Finset.univ.filter (· ≤ m)) - gpath z e a k u v (Finset.univ.filter (· < m)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CechConstVanish».«term_gt» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_term_gt_43f2bfd5aea1
