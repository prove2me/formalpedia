-- Prove2me | Theorems.hex_d0.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_join_66a44e0fa4d4
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_join_66a44e0fa4d4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:34:52.526896+00:00
-- url     : https://prove2.me/theorems/d031e16c-d6bf-5b89-b619-122db29fb93b
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization prod join 66a44e0fa4d4: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization prod join 66a44e0fa4d4
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization prod join 66a44e0fa4d4 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization prod join 66a44e0fa4d4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqChartRing.lean#L423-L428
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqChartRing.lean#L423-L428

import Mathlib
import Definitions.hex_c6.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreTer
import Definitions.hex_db.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinEqAmple
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
variable {N N' m : ℕ}
variable {x' : Fin (N' + 1) → Ω} {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_join_66a44e0fa4d4 (s : Fin m → Ω) (β : Unit ⊕ (Unit ⊕ Unit) → ℤ) (i' : Fin (N' + 1)) (i : Fin (N + 1))
    (j : Fin m) :
    ∏ k, IndefiniteRowSideFullHecke.Kleiman2.joinVec (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') (graphVec x s) ⟨k, joinChart3 i' i j k⟩ ^ (-β k) =
      x' i' ^ (-β (Sum.inl ())) * (x i ^ (-β (Sum.inr (Sum.inl ()))) * s j ^ (-β (Sum.inr (Sum.inr ())))) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«prod_join» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_join_66a44e0fa4d4
