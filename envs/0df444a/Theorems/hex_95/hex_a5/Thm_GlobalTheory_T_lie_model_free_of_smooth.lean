-- Prove2me | Theorems.hex_95.hex_a5.Thm_GlobalTheory_T_lie_model_free_of_smooth
-- name    : GlobalTheory.T.lie_model_free_of_smooth
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:59:51.315349+00:00
-- url     : https://prove2.me/theorems/95a5bc5e-aa0b-5e74-a5ed-1a52924eb41c
-- title:
--   T: lie model free of smooth
-- statement:
--   The T construction uses the lie model free of smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieModelFreeOfSmoothStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieModelFreeOfSmoothStatement.lean#L7-L8

import Mathlib
import Definitions.hex_78.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFreeOfSmooth
import Mathlib
import Definitions.hex_1e.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModel
import Definitions.hex_52.hex_62.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFreeOfSmoothStatement
import Theorems.hex_1b.hex_1d.Thm_GlobalTheory_CompanionTheory_Relay_lie_model_free_of_smooth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lie_model_free_of_smooth : ∀ (S : Scheme.{0}) (G : Over S) [GrpObj G] (g : ℕ), SmoothOfRelativeDimension g G.hom → ∀ (R : Type) [CommRing R] [IsLocalRing R] (x : Spec (CommRingCat.of R) ⟶ S) (E : Type) [AddCommGroup E] [Module R E] (M : LieModel G x E), Nonempty (Module.Basis (Fin g) R E) := by sorry
