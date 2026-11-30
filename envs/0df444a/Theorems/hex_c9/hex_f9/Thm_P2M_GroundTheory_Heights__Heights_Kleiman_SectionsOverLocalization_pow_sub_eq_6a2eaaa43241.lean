-- Prove2me | Theorems.hex_c9.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_pow_sub_eq_6a2eaaa43241
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_pow_sub_eq_6a2eaaa43241
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:34:07.30418+00:00
-- url     : https://prove2.me/theorems/c9f9efb8-275b-5662-a51e-e3604d0620cb
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization pow sub eq 6a2eaaa43241: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization pow sub eq 6a2eaaa43241
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization pow sub eq 6a2eaaa43241 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization pow sub eq 6a2eaaa43241 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PBundlePair.lean#L33-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PBundlePair.lean#L33-L42

import Mathlib
import Definitions.hex_21.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisLast
import Definitions.hex_47.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerAlt
import Definitions.hex_6a.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerExtra
import Definitions.hex_72.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PExtension
import Definitions.hex_2c.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PBundlePair
import Theorems.hex_7a.hex_30.Thm_GroundTheory_Arith_Toric_LowerBound_pow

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_pow_sub_eq_6a2eaaa43241 (Q : Kleiman.SubSystem S x Ω) (I : Kleiman.Chart x) (b : ℕ) :
    (Q.pow b).sub I = Q.sub I ^ b := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«pow_sub_eq» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_pow_sub_eq_6a2eaaa43241
