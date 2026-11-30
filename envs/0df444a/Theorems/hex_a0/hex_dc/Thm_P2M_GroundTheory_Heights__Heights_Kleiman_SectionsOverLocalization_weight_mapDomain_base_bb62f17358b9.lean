-- Prove2me | Theorems.hex_a0.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_weight_mapDomain_base_bb62f17358b9
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_weight_mapDomain_base_bb62f17358b9
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:35:02.578331+00:00
-- url     : https://prove2.me/theorems/a0dc1f78-166f-5cdf-be52-699bbd2286f5
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization weight map Domain base bb62f17358b9: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization weight map Domain bas
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization weight map Domain base bb62f17358b9 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization weight map Domain base bb62f17358b9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/RenameBaseHomogeneousComponent.lean#L16-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/RenameBaseHomogeneousComponent.lean#L16-L32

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_weight_mapDomain_base_bb62f17358b9 (e : Fin (N + 1) →₀ ℕ) :
    Finsupp.weight (NumbersDVR.blockWeight (graphIdx N m))
        (Finsupp.mapDomain (fun a : Fin (N + 1) => (⟨baseBlock, a⟩ : Σ c, graphIdx N m c)) e) =
      Sum.elim (fun _ => e.degree) (fun _ => 0) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«weight_mapDomain_base» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_weight_mapDomain_base_bb62f17358b9
