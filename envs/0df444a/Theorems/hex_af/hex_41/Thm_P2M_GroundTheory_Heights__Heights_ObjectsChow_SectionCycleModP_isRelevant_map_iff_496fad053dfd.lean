-- Prove2me | Theorems.hex_af.hex_41.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_SectionCycleModP_isRelevant_map_iff_496fad053dfd
-- name    : P2M_GroundTheory_Heights__Heights_ObjectsChow_SectionCycleModP_isRelevant_map_iff_496fad053dfd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:58:39.262131+00:00
-- url     : https://prove2.me/theorems/af41a0f5-7d66-5cfb-a863-f0c9e694b802
-- title:
--   P2 M Ground Theory Heights  Heights Objects Chow Section Cycle Mod P is Relevant map iff 496fad053dfd: P2 M Ground Theory Heights  Heights Objects Chow Section Cycle Mod P is Relevant map iff 496fad05
-- statement:
--   The P2 M Ground Theory Heights  Heights Objects Chow Section Cycle Mod P is Relevant map iff 496fad053dfd construction uses the P2 M Ground Theory Heights  Heights Objects Chow Section Cycle Mod P is Relevant map iff 496fad053dfd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PSectionCycleModP.lean#L61-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PSectionCycleModP.lean#L61-L69

import Mathlib
import Definitions.hex_5c.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsSectionCycleModP
import Definitions.hex_cd.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LengthLocalizedModuleQuotient
import Definitions.hex_ba.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialMultAt
import Definitions.hex_23.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PSectionCycleModP
import Theorems.hex_1f.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_VerticalPartMultiplicity_isRelevant_map_iff_73b1e612cfb4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open GroundTheory.Heights₂.Heights.ObjectsChow
open GroundTheory.Heights₂.Heights.ObjectsChow.SectionCycleModP
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsMultiProjPrime)
variable {n : ℕ} {F : Type} [Field F]

theorem P2M_GroundTheory_Heights__Heights_ObjectsChow_SectionCycleModP_isRelevant_map_iff_496fad053dfd (hF : Function.Surjective (Int.castRingHom F)) {W' : Ideal (MRing (PBlk n))}
    (hk : RingHom.ker (red n F) ≤ W') :
    IsRelevant (W'.map (red n F)) ↔ ReciprocityTheory.ChartRestriction.G.Geo.IsRelevant W' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ObjectsChow».«SectionCycleModP».«isRelevant_map_iff» := P2M_GroundTheory_Heights__Heights_ObjectsChow_SectionCycleModP_isRelevant_map_iff_496fad053dfd
