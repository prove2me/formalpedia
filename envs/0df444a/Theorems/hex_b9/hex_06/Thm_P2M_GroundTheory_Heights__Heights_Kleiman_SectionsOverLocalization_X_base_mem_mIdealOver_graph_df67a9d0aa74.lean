-- Prove2me | Theorems.hex_b9.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_X_base_mem_mIdealOver_graph_df67a9d0aa74
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_X_base_mem_mIdealOver_graph_df67a9d0aa74
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:33:52.146385+00:00
-- url     : https://prove2.me/theorems/b9066d36-0534-52b3-85ab-5bc460f3daa2
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization X base mem m Ideal Over graph df67a9d0aa74: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization X base mem m I
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization X base mem m Ideal Over graph df67a9d0aa74 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization X base mem m Ideal Over graph df67a9d0aa74 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/XBaseMemMIdealOverGraph.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/XBaseMemMIdealOverGraph.lean#L22-L25

import Mathlib
import Definitions.hex_ca.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraTail
import Definitions.hex_a3.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerRest
import Definitions.hex_5a.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerSide
import Definitions.hex_cc.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerLast
import Definitions.hex_fb.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_XBaseMemMIdealOverGraph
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
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N m : ℕ} {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_X_base_mem_mIdealOver_graph_df67a9d0aa74 (s : Fin m → Ω) {i : Fin (N + 1)} (hi : x i = 0) :
    (X ⟨baseBlock, i⟩ : NumbersDVR.MRing (graphIdx N m) S) ∈ mIdealOver S (graphVec x s) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«X_base_mem_mIdealOver_graph» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_X_base_mem_mIdealOver_graph_df67a9d0aa74
