-- Prove2me | Theorems.hex_7c.hex_75.Thm_GlobalTheory_T_surjective_open_containing_closedFibre_smooth_square
-- name    : GlobalTheory.T.surjective_open_containing_closedFibre_smooth_square
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:40:41.581359+00:00
-- url     : https://prove2.me/theorems/7c75274b-f80d-54e7-bdd8-7b8ca502895b
-- title:
--   T: surjective open containing closed Fibre smooth square
-- statement:
--   The T construction uses the surjective open containing closed Fibre smooth square property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SurjectiveOpenContainingClosedFibreSmoothSquareStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SurjectiveOpenContainingClosedFibreSmoothSquareStatement.lean#L10-L11

import Mathlib
import Definitions.hex_96.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveOpenContainingClosedFibreSmoothSquare
import Definitions.hex_4b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairUOver
import Definitions.hex_1c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveOpenContainingClosedFibreSmoothSquareStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.surjective_open_containing_closedFibre_smooth_square : ∀ {R : Type} [CommRing R] [IsLocalRing R] (U : Over (Sp R)), Smooth U.hom → Surjective U.hom → ∀ (V : (U ⊗ U).left.Opens), (∀ z : (U ⊗ U).left, (U ⊗ U).hom z = closedPoint R → z ∈ V) → Surjective (V.ι ≫ (U ⊗ U).hom) := by sorry
