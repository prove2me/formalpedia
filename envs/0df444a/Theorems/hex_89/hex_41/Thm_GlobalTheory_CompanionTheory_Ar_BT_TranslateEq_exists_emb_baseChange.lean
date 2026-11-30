-- Prove2me | Theorems.hex_89.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_BT_TranslateEq_exists_emb_baseChange
-- name    : GlobalTheory.CompanionTheory.Ar.BT.TranslateEq.exists_emb_baseChange
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:58:29.792869+00:00
-- url     : https://prove2.me/theorems/8941cd01-14fd-5583-bc77-a451b70bbf18
-- title:
--   Translate Eq: exists emb base Change
-- statement:
--   The Translate Eq construction uses the exists emb base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsTensorOrderOfCover.lean#L362-L405
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsTensorOrderOfCover.lean#L362-L405

import Mathlib
import Definitions.hex_96.hex_56.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NonemptyEquivOfCardHom
import Definitions.hex_b7.hex_3f.Def_Development_AutomorphicSpectrum_ParallelStatements_ParallelGeometry_TensorOrderReduction
import Definitions.hex_9f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharacterSectionMultiplicative
import Definitions.hex_c5.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderValueEval
import Definitions.hex_7a.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusPointOverFractionField
import Definitions.hex_5f.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsTensorOrderOfCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.TranslateEq
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.TensorOrderReduction
open scoped TensorProduct
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T]

theorem GlobalTheory.CompanionTheory.Ar.BT.TranslateEq.exists_emb_baseChange : ∀ (R : Type) [CommRing R] [IsDomain R] (T : Type) [CommGroup T] (Γ : QFGroup R T) (A : Subalgebra R (T → R)) (j : Γ.G.left ⟶ Spec (CommRingCat.of A)), Γ.IsEmb A j → IsOpenImmersion j → ∀ (R' : Type) [CommRing R'] [IsDomain R'] [Algebra R R'] (Γ' : QFGroup R' T) (F : Γ'.G.left ⟶ Γ.G.left), Γ'.IsBaseChange Γ (algebraMap R R') F → ∀ (ev : R' ⊗[R] A →ₐ[R'] (T → R')), (∀ (a : A) (t : T), ev (1 ⊗ₜ[R] a) t = algebraMap R R' (a.1 t)) → ∃ j' : Γ'.G.left ⟶ Spec (CommRingCat.of (R' ⊗[R] A)), IsOpenImmersion j' ∧ (∀ t : T, (Γ'.pt t).left ≫ j' = Spec.map (CommRingCat.ofHom ((algebraMap R' (FractionRing R')).comp ((Pi.evalRingHom (fun _ : T => R') t).comp ev.toRingHom)))) ∧ ∀ (Q : PrimeSpectrum (R' ⊗[R] A)) (g : Γ.G.left), (∀ a : A, (1 : R') ⊗ₜ[R] a ∈ Q.asIdeal ↔ a ∈ (j g).asIdeal) → ∃ g' : Γ'.G.left, j' g' = Q := by sorry
