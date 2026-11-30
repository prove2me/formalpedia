-- Prove2me | Theorems.hex_61.hex_fb.Thm_GlobalTheory_T_exists_lie_model
-- name    : GlobalTheory.T.exists_lie_model
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:19:26.221811+00:00
-- url     : https://prove2.me/theorems/61fb136e-037b-43fc-9bcc-e0a2d017d522
-- title:
--   T: exists lie model
-- statement:
--   The T construction uses the exists lie model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsLieModelStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsLieModelStatement.lean#L7-L8

import Mathlib
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Mathlib
import Definitions.hex_1e.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModel
import Definitions.hex_5b.hex_32.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModelStatement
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

theorem GlobalTheory.T.exists_lie_model : ∀ (S : Scheme.{0}) (G : Over S) [GrpObj G] [IsCommMonObj G] (R : Type) [CommRing R] (x : Spec (CommRingCat.of R) ⟶ S), ∃ (E : Type) (_ : AddCommGroup E) (_ : Module R E), Nonempty (LieModel G x E) := by sorry
