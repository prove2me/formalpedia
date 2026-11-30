-- Prove2me | Theorems.hex_96.hex_6e.Thm_GlobalTheory_CompanionTheory_Ar_LieProj_lie_finite_projective_baseChange
-- name    : GlobalTheory.CompanionTheory.Ar.LieProj.lie_finite_projective_baseChange
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:14:50.023659+00:00
-- url     : https://prove2.me/theorems/966e1fa0-5636-5dea-a165-f81d4804c99e
-- title:
--   Lie Proj: lie finite projective base Change
-- statement:
--   The Lie Proj construction uses the lie finite projective base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieModelFiniteBaseChange.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieModelFiniteBaseChange.lean#L9-L10

import Mathlib
import Definitions.hex_1e.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModel
import Definitions.hex_ec.hex_52.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLie
import Definitions.hex_a0.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieProj

theorem GlobalTheory.CompanionTheory.Ar.LieProj.lie_finite_projective_baseChange : ∀ (S : Scheme.{0}) (G : Over S) [GrpObj G] [Smooth G.hom] (R : Type) [CommRing R] (x : Spec (CommRingCat.of R) ⟶ S) (L : Type) [AddCommGroup L] [Module R L] (M : LieModel G x L), Module.Finite R L ∧ Module.Projective R L ∧ ∀ (R' : Type) [CommRing R'] [Algebra R R'] (L' : Type) [AddCommGroup L'] [Module R' L'] [Module R L'] [IsScalarTower R R' L'] (M' : LieModel G (Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ x) L') (β : L →ₗ[R] L'), (∀ e, (M'.pt (β e)).left = Spec.map (CommRingCat.ofHom (dualMap (algebraMap R R'))) ≫ (M.pt e).left) → IsBaseChange R' β := by sorry
