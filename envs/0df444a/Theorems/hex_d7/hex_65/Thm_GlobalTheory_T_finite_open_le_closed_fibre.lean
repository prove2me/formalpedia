-- Prove2me | Theorems.hex_d7.hex_65.Thm_GlobalTheory_T_finite_open_le_closed_fibre
-- name    : GlobalTheory.T.finite_open_le_closed_fibre
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:18:03.671607+00:00
-- url     : https://prove2.me/theorems/d7657f97-f57b-5641-ae12-3efd815f71de
-- title:
--   T: finite open le closed fibre
-- statement:
--   The T construction uses the finite open le closed fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FiniteOpenLeClosedFibreStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FiniteOpenLeClosedFibreStatement.lean#L6-L7

import Mathlib
import Definitions.hex_45.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteOpenLeClosedFibre
import Mathlib
import Definitions.hex_e7.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteOpenLeClosedFibreStatement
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

theorem GlobalTheory.T.finite_open_le_closed_fibre : ∀ (R : Type) [CommRing R] [IsLocalRing R] (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of R)) (U U' : X.Opens), IsFinite (U.ι ≫ f) → (∀ x : X, f x = IsLocalRing.closedPoint R → x ∈ U') → U ≤ U' := by sorry
