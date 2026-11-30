-- Prove2me | Theorems.hex_88.hex_58.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_constD_sq_fa48f201119e
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_constD_sq_fa48f201119e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:29:33.173646+00:00
-- url     : https://prove2.me/theorems/8858bc97-5b26-56da-a413-52c78223f27c
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Const Vanish const D sq fa48f201119e: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Const Vani
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Const Vanish const D sq fa48f201119e construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Const Vanish const D sq fa48f201119e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CechConstVanish.lean#L159-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CechConstVanish.lean#L159-L203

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_constD_sq_fa48f201119e (z : Cell K ι 1 → V) (a : ∀ k, ι k) (k k' : K) (hk : k < k') (u v : ι k) (u' v' : ι k')
    (h : u < v) (h' : u' < v') :
    constD K ι V 1 z (sq a k k' hk.ne u v u' v' h.ne h'.ne) =
      z (edge (Function.update a k v) k' u' v' h'.ne) - z (edge (Function.update a k u) k' u' v' h'.ne)
        - z (edge (Function.update a k' v') k u v h.ne) + z (edge (Function.update a k' u') k u v h.ne) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CechConstVanish».«constD_sq» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_constD_sq_fa48f201119e
