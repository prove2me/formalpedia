-- Prove2me | Theorems.hex_c0.hex_00.Thm_P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_eq_chowHeight_7d8a7848fa01
-- name    : P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_eq_chowHeight_7d8a7848fa01
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T17:56:23.87237+00:00
-- url     : https://prove2.me/theorems/c000ca75-c13a-4061-a7c8-9c251e9f6604
-- title:
--   P2 M Ground Theory Heights  Heights Chow Height Rec Q chow Ht At eq chow Height 7d8a7848fa01: P2 M Ground Theory Heights  Heights Chow Height Rec Q chow Ht At eq chow Height 7d8a7848fa01
-- statement:
--   The P2 M Ground Theory Heights  Heights Chow Height Rec Q chow Ht At eq chow Height 7d8a7848fa01 construction uses the P2 M Ground Theory Heights  Heights Chow Height Rec Q chow Ht At eq chow Height 7d8a7848fa01 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PChowHeightRecQ.lean#L87-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PChowHeightRecQ.lean#L87-L102

import Mathlib
import Definitions.hex_0c.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PRecQOfRecursion
import Definitions.hex_90.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PRecursion
import Definitions.hex_f1.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_ContinuousHermNormGroup
import Definitions.hex_fa.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PBaseChangeAvoid
import Definitions.hex_3e.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_Imports
import Definitions.hex_44.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PChowHeightRecQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
noncomputable section
open GroundTheory.Heights₂.Heights.ChowHeightRecQ
open MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsArithVar IsHorizontal divSupp multAt geoNum charOf arInt)
variable {n : ℕ}

theorem P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_eq_chowHeight_7d8a7848fa01 (S : Matrix (Fin n) (Fin n) ℂ) (hS : IsUnit S) {e δ : ℕ}
    (f : MvPolynomial (Fin (e + 1) × Fin n) ℚ) :
    chowHtAt (ObjectsHeight.ofPointMatrix S hS) (e + 1) δ f = IndefiniteRowSideFullHecke.ArithBezout.chowHeight S f δ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowHeightRecQ».«chowHtAt_eq_chowHeight» := P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_eq_chowHeight_7d8a7848fa01
