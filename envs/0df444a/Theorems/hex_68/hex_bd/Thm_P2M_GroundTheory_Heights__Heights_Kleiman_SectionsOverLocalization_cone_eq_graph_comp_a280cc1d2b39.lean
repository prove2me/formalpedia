-- Prove2me | Theorems.hex_68.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_cone_eq_graph_comp_a280cc1d2b39
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_cone_eq_graph_comp_a280cc1d2b39
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:33:48.748324+00:00
-- url     : https://prove2.me/theorems/68bd6c9b-8c60-5520-95eb-7470581b14ca
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization cone eq graph comp a280cc1d2b39: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization cone eq graph comp a280cc
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization cone eq graph comp a280cc1d2b39 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization cone eq graph comp a280cc1d2b39 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsMultiProjPrimeMIdealOverGraph.lean#L107-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsMultiProjPrimeMIdealOverGraph.lean#L107-L114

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_cone_eq_graph_comp_a280cc1d2b39 (x : Fin (N + 1) → Ω) (s : Fin m → Ω) :
    Kleiman.cone (S := S) x =
      ((aeval fun _ : Unit ⊕ Unit => (Polynomial.X : Polynomial Ω)).restrictScalars S).comp
        ((mConeMapOver S (graphVec x s)).comp
          (rename fun a : Fin (N + 1) => (⟨baseBlock, a⟩ : Σ b, graphIdx N m b))) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«cone_eq_graph_comp» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_cone_eq_graph_comp_a280cc1d2b39
