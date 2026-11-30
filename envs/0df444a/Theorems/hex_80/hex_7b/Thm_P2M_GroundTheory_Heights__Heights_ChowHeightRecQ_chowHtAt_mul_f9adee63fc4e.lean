-- Prove2me | Theorems.hex_80.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_mul_f9adee63fc4e
-- name    : P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_mul_f9adee63fc4e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T17:55:08.972409+00:00
-- url     : https://prove2.me/theorems/807b9cca-3f8f-4018-ac83-e8a5b3ce897a
-- title:
--   P2 M Ground Theory Heights  Heights Chow Height Rec Q chow Ht At mul f9adee63fc4e: P2 M Ground Theory Heights  Heights Chow Height Rec Q chow Ht At mul f9adee63fc4e
-- statement:
--   The P2 M Ground Theory Heights  Heights Chow Height Rec Q chow Ht At mul f9adee63fc4e construction uses the P2 M Ground Theory Heights  Heights Chow Height Rec Q chow Ht At mul f9adee63fc4e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PChowHeightRecQ.lean#L40-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PChowHeightRecQ.lean#L40-L48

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

theorem P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_mul_f9adee63fc4e (h : HermNorm n) (k δ₁ δ₂ : ℕ) {f₁ f₂ : MvPolynomial (Fin k × Fin n) ℚ}
    (h₁ : f₁ ≠ 0) (h₂ : f₂ ≠ 0) :
    chowHtAt h k (δ₁ + δ₂) (f₁ * f₂) = chowHtAt h k δ₁ f₁ + chowHtAt h k δ₂ f₂ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowHeightRecQ».«chowHtAt_mul» := P2M_GroundTheory_Heights__Heights_ChowHeightRecQ_chowHtAt_mul_f9adee63fc4e
