-- Prove2me | Theorems.hex_70.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_subsingleton_loc_of_block_1139a05bbfb5
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_subsingleton_loc_of_block_1139a05bbfb5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:37:04.325981+00:00
-- url     : https://prove2.me/theorems/704cf913-b96a-534f-b8c4-4d7ad5a7fa52
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization subsingleton loc of block 1139a05bbfb5: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization subsingleton loc o
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization subsingleton loc of block 1139a05bbfb5 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization subsingleton loc of block 1139a05bbfb5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CechHcSubsingletonOfBlock.lean#L38-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CechHcSubsingletonOfBlock.lean#L38-L56

import Mathlib
import Definitions.hex_a0.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreFurther
import Definitions.hex_6f.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsMultiHomogIdealSpanSingleton
import Definitions.hex_0d.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CechHcSubsingletonOfBlock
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (cechHc quotPart Cell CechC cellMon cechZc cechBc)
noncomputable section
variable {F : Type} [Field F] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)]
  [∀ k, LinearOrder (ι k)]
omit [Fintype K] [LinearOrder K] [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_subsingleton_loc_of_block_1139a05bbfb5 {V : Ideal (MvPolynomial (Σ k, ι k) F)} {k : K}
    (hk : ∀ i, (X ⟨k, i⟩ : MvPolynomial (Σ k, ι k) F) ∈ V) (I : ∀ k, Finset (ι k)) (hI : (I k).Nonempty) :
    Subsingleton (LocalizedModule (cellMon F I) (MvPolynomial (Σ k, ι k) F ⧸ V)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«subsingleton_loc_of_block» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_subsingleton_loc_of_block_1139a05bbfb5
