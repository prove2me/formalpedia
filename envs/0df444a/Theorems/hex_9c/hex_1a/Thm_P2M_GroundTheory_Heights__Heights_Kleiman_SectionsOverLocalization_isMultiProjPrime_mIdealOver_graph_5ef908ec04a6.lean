-- Prove2me | Theorems.hex_9c.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isMultiProjPrime_mIdealOver_graph_5ef908ec04a6
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isMultiProjPrime_mIdealOver_graph_5ef908ec04a6
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:36:16.231792+00:00
-- url     : https://prove2.me/theorems/9c1ac8ee-30d1-46d8-94b6-896aab5db617
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Multi Proj Prime m Ideal Over graph 5ef908ec04a6: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Mu
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Multi Proj Prime m Ideal Over graph 5ef908ec04a6 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization is Multi Proj Prime m Ideal Over graph 5ef908ec04a6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsMultiProjPrimeMIdealOverGraph.lean#L129-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsMultiProjPrimeMIdealOverGraph.lean#L129-L131

import Mathlib
import Definitions.hex_bf.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsGraphGenTwistBundleZero
import Definitions.hex_d1.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsMultiProjPrimeMIdealOverGraph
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mConeMapOver mIdealOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N m : ℕ}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isMultiProjPrime_mIdealOver_graph_5ef908ec04a6 (x : Fin (N + 1) → Ω) (s : Fin m → Ω) (hx : ∃ i, x i ≠ 0)
    (hs : ∃ j, s j ≠ 0) : NumbersDVR.IsMultiProjPrime (R := S) (mIdealOver S (graphVec x s)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«isMultiProjPrime_mIdealOver_graph» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isMultiProjPrime_mIdealOver_graph_5ef908ec04a6
