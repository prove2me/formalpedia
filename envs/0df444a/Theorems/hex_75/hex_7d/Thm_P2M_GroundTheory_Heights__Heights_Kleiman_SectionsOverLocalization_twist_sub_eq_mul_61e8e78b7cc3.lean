-- Prove2me | Theorems.hex_75.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_twist_sub_eq_mul_61e8e78b7cc3
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_twist_sub_eq_mul_61e8e78b7cc3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:50:05.682551+00:00
-- url     : https://prove2.me/theorems/757d45c0-d646-5659-bac6-966ad5d45474
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization twist sub eq mul 61e8e78b7cc3: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization twist sub eq mul 61e8e78b7c
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization twist sub eq mul 61e8e78b7cc3 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization twist sub eq mul 61e8e78b7cc3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PBundlePair.lean#L20-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PBundlePair.lean#L20-L31

import Mathlib
import Definitions.hex_21.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisLast
import Definitions.hex_47.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerAlt
import Definitions.hex_6a.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerExtra
import Definitions.hex_72.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PExtension
import Definitions.hex_2c.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PBundlePair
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
open scoped Pointwise
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
noncomputable section
variable {S : Type} [CommRing S] {N : ℕ} {Ω : Type} [Field Ω] [Algebra S Ω] {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_twist_sub_eq_mul_61e8e78b7cc3 (F Q : Kleiman.SubSystem S x Ω) (I : Kleiman.Chart x) :
    (F.twist Q).sub I = Q.sub I * F.sub I := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«twist_sub_eq_mul» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_twist_sub_eq_mul_61e8e78b7cc3
