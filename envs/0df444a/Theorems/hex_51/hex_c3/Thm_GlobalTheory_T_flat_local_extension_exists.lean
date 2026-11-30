-- Prove2me | Theorems.hex_51.hex_c3.Thm_GlobalTheory_T_flat_local_extension_exists
-- name    : GlobalTheory.T.flat_local_extension_exists
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:51:03.780563+00:00
-- url     : https://prove2.me/theorems/51c3a87c-2735-4a01-9713-a9e3cc513474
-- title:
--   T: flat local extension exists
-- statement:
--   The T construction uses the flat local extension exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlatLocalExtensionExistsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlatLocalExtensionExistsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_7b.hex_40.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatLocalExtensionExists
import Mathlib
import Definitions.hex_75.hex_69.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatLocalExtensionExistsStatement
import Theorems.hex_38.hex_ee.Thm_GlobalTheory_CompanionTheory_Relay_flat_local_extension_exists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.flat_local_extension_exists : ∀ (R : Type) [CommRing R] (X Y : Scheme.{0}) (j : X ⟶ Y) (q : Y ⟶ Spec (CommRingCat.of R)) [LocallyOfFinitePresentation j], (∀ (P : Ideal R) [P.IsPrime], ∃ (R' : Type) (_ : CommRing R') (_ : IsLocalRing R') (_ : Algebra R R') (X' Y' : Scheme.{0}) (j' : X' ⟶ Y') (q' : Y' ⟶ Spec (CommRingCat.of R')) (a : X' ⟶ X) (b : Y' ⟶ Y) (U : X'.Opens), Module.Flat R R' ∧ (IsLocalRing.maximalIdeal R').comap (algebraMap R R') = P ∧ IsPullback b q' q (Spec.map (CommRingCat.ofHom (algebraMap R R'))) ∧ IsPullback a j' j b ∧ IsOpenImmersion (U.ι ≫ j') ∧ ∀ x : X', q' (j' x) = IsLocalRing.closedPoint R' → x ∈ U) → IsOpenImmersion j := by sorry
