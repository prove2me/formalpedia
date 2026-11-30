-- Prove2me | Theorems.hex_90.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_rename_base_homogeneousComponent_44e7d6a3f3ea
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_rename_base_homogeneousComponent_44e7d6a3f3ea
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:59:53.596277+00:00
-- url     : https://prove2.me/theorems/90d5c2f2-5399-5e99-b287-a141bf706d24
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization rename base homogeneous Component 44e7d6a3f3ea: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization rename bas
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization rename base homogeneous Component 44e7d6a3f3ea construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization rename base homogeneous Component 44e7d6a3f3ea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/RenameBaseHomogeneousComponent.lean#L34-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/RenameBaseHomogeneousComponent.lean#L34-L54

import Mathlib
import Definitions.hex_a3.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerRest
import Definitions.hex_68.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestFurther
import Definitions.hex_87.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PCutRegular
import Definitions.hex_ba.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RenameBaseHomogeneousComponent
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver)
variable {k : Type} [Field k] {N m : ℕ}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_rename_base_homogeneousComponent_44e7d6a3f3ea (d : ℕ) (f : Kleiman.Poly k N) :
    rename (fun a : Fin (N + 1) => (⟨baseBlock, a⟩ : Σ c, graphIdx N m c)) (homogeneousComponent d f) =
      weightedHomogeneousComponent (NumbersDVR.blockWeight (graphIdx N m)) (Sum.elim (fun _ => d) (fun _ => 0))
        (rename (fun a : Fin (N + 1) => (⟨baseBlock, a⟩ : Σ c, graphIdx N m c)) f) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«rename_base_homogeneousComponent» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_rename_base_homogeneousComponent_44e7d6a3f3ea
