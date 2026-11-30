-- Prove2me | Theorems.hex_93.hex_03.Thm_GroundTheory_Arith_Abelian_eq_of_zwPoly_eq_zero
-- name    : GroundTheory.Arith.Abelian.eq_of_zwPoly_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:16:07.805103+00:00
-- url     : https://prove2.me/theorems/9303b26d-773f-55a2-9a66-66d3d0a57089
-- title:
--   Abelian: eq of zw Poly eq zero
-- statement:
--   The Abelian construction uses the eq of zw Poly eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L154-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L154-L162

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open PowerSeries
noncomputable section
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
variable {A : Type*} [CommRing A] (V : WeierstrassCurve A)

theorem GroundTheory.Arith.Abelian.eq_of_zwPoly_eq_zero {z w w' : A} (h : zwPoly V z w = 0) (h' : zwPoly V z w' = 0)
    (hu : IsUnit (1 - (V.a₁ * z + V.a₂ * z ^ 2 + V.a₃ * (w + w') + V.a₄ * z * (w + w') +
      V.a₆ * (w ^ 2 + w * w' + w' ^ 2)))) : w = w' := by sorry
