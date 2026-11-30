-- Prove2me | Theorems.hex_95.hex_07.Thm_GlobalTheory_CompanionTheory_Ar_BT_isFinite_open_le_of_closedFibre_le
-- name    : GlobalTheory.CompanionTheory.Ar.BT.isFinite_open_le_of_closedFibre_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:24:09.012702+00:00
-- url     : https://prove2.me/theorems/950796d1-87e5-55f9-899b-7e09c3b54209
-- title:
--   BT: is Finite open le of closed Fibre le
-- statement:
--   The BT construction uses the is Finite open le of closed Fibre le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FiniteOpenLeClosedFibre.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FiniteOpenLeClosedFibre.lean#L7-L8

import Mathlib
import Definitions.hex_4b.hex_4f.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ValAtRestrict
import Definitions.hex_45.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteOpenLeClosedFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT

theorem GlobalTheory.CompanionTheory.Ar.BT.isFinite_open_le_of_closedFibre_le : ∀ (R : Type) [CommRing R] [IsLocalRing R] (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of R)) (U U' : X.Opens), IsFinite (U.ι ≫ f) → (∀ x : X, f x = IsLocalRing.closedPoint R → x ∈ U') → U ≤ U' := by sorry
