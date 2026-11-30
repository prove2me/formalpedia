-- Prove2me | Theorems.hex_6c.hex_28.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_SectionCycleModP_localMult_map_c6b563552cbf
-- name    : P2M_GroundTheory_Heights__Heights_ObjectsChow_SectionCycleModP_localMult_map_c6b563552cbf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:58:39.17567+00:00
-- url     : https://prove2.me/theorems/6c2842ae-2367-5029-b22e-d21c70bf96f5
-- title:
--   P2 M Ground Theory Heights  Heights Objects Chow Section Cycle Mod P local Mult map c6b563552cbf: P2 M Ground Theory Heights  Heights Objects Chow Section Cycle Mod P local Mult map c6b563552cbf
-- statement:
--   The P2 M Ground Theory Heights  Heights Objects Chow Section Cycle Mod P local Mult map c6b563552cbf construction uses the P2 M Ground Theory Heights  Heights Objects Chow Section Cycle Mod P local Mult map c6b563552cbf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PSectionCycleModP.lean#L71-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PSectionCycleModP.lean#L71-L89

import Mathlib
import Definitions.hex_5c.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsSectionCycleModP
import Definitions.hex_cd.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LengthLocalizedModuleQuotient
import Definitions.hex_ba.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialMultAt
import Definitions.hex_23.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PSectionCycleModP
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

theorem P2M_GroundTheory_Heights__Heights_ObjectsChow_SectionCycleModP_localMult_map_c6b563552cbf (hF : Function.Surjective (Int.castRingHom F)) {J W' : Ideal (MRing (PBlk n))}
    [hW' : W'.IsPrime] (hJ : RingHom.ker (red n F) ≤ J) (hJW : J ≤ W') :
    localMult (J.map (red n F)) (W'.map (red n F)) = ReciprocityTheory.ChartRestriction.G.Geo.multAt J W' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ObjectsChow».«SectionCycleModP».«localMult_map» := P2M_GroundTheory_Heights__Heights_ObjectsChow_SectionCycleModP_localMult_map_c6b563552cbf
