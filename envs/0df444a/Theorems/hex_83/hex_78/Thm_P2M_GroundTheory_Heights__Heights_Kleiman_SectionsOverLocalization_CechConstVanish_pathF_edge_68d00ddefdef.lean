-- Prove2me | Theorems.hex_83.hex_78.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_pathF_edge_68d00ddefdef
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_pathF_edge_68d00ddefdef
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:31:19.090976+00:00
-- url     : https://prove2.me/theorems/837853ac-3c82-56b3-b4df-b55353d07f14
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Const Vanish path F edge 68d00ddefdef: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Const Van
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Const Vanish path F edge 68d00ddefdef construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Cech Const Vanish path F edge 68d00ddefdef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CechConstVanish.lean#L458-L473
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CechConstVanish.lean#L458-L473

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_pathF_edge_68d00ddefdef :
    pathF z e (Function.update a k v) - pathF z e (Function.update a k u) = oz z a k u v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«CechConstVanish».«pathF_edge» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_CechConstVanish_pathF_edge_68d00ddefdef
