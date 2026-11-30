-- Prove2me | Theorems.hex_c8.hex_30.Thm_GlobalTheory_PinchPoints_closedImmersion_of_isPullback
-- name    : GlobalTheory.PinchPoints.closedImmersion_of_isPullback
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:18:15.331289+00:00
-- url     : https://prove2.me/theorems/c8300412-e402-5eb3-a993-20a509b613eb
-- title:
--   Pinch Points: closed Immersion of is Pullback
-- statement:
--   The Pinch Points construction uses the closed Immersion of is Pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointsOfSchemeOverArtinianFibreProduct.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointsOfSchemeOverArtinianFibreProduct.lean#L24-L27

import Mathlib
import Definitions.hex_d1.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointsOfSchemeOverArtinianFibreProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open GlobalTheory GlobalTheory.PinchPoints

theorem GlobalTheory.PinchPoints.closedImmersion_of_isPullback {W X Y Z : Scheme.{0}} {fst : W ⟶ X} {snd : W ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g) [IsClosedImmersion g] :
    IsClosedImmersion fst := by sorry
