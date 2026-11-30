-- Prove2me | Theorems.hex_70.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_coe_subringCongr_8b7dd9859e10
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_coe_subringCongr_8b7dd9859e10
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:43:32.914692+00:00
-- url     : https://prove2.me/theorems/707bc909-7514-42fc-8dbf-8fc7e5f94570
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization coe subring Congr 8b7dd9859e10: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization coe subring Congr 8b7dd985
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization coe subring Congr 8b7dd9859e10 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization coe subring Congr 8b7dd9859e10 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PTwinRestrictionSame.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PTwinRestrictionSame.lean#L11-L13

import Mathlib
import Definitions.hex_7b.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_HypsFurther
import Definitions.hex_bc.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CoeNeZeroOfNotMem
import Definitions.hex_1b.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTwinRestrictionSame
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
open IndefiniteRowSideFullHecke.Kleiman2 (locIn modelPts SameModel modVec resImage ResField)

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_coe_subringCongr_8b7dd9859e10 {R : Type*} [Ring R] {s t : Subring R} (h : s = t) (x : s) :
    ((RingEquiv.subringCongr h x : t) : R) = x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«coe_subringCongr» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_coe_subringCongr_8b7dd9859e10
