-- Prove2me | Theorems.hex_94.hex_e8.Thm_GlobalTheory_FlatHilbAff_exists_flat_ideal
-- name    : GlobalTheory.FlatHilbAff.exists_flat_ideal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:39:19.54967+00:00
-- url     : https://prove2.me/theorems/94e82408-d95b-4ba7-bf58-a69b3d7f6877
-- title:
--   Flat Hilb Aff: exists flat ideal
-- statement:
--   The Flat Hilb Aff construction uses the exists flat ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFlatIdealValuationRingPullback.lean#L10-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFlatIdealValuationRingPullback.lean#L10-L50

import Mathlib
import Definitions.hex_80.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsAlt
import Definitions.hex_7d.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlatIdealValuationRingPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
open GlobalTheory GlobalTheory.FlatHilbAff
attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem GlobalTheory.FlatHilbAff.exists_flat_ideal : ∀ (V K : Type) [CommRing V] [IsDomain V] [ValuationRing V] [Field K] [Algebra V K] [IsFractionRing V K] (X X' : Scheme.{0}) [IsAffine X] [IsAffine X'] (p : X ⟶ Spec (CommRingCat.of V)) (p' : X' ⟶ Spec (CommRingCat.of K)) (b : X' ⟶ X), IsPullback b p' p (Spec.map (CommRingCat.ofHom (algebraMap V K))) → ∀ I : Ideal Γ(X', ⊤), ∃ J : Ideal Γ(X, ⊤), ((Ideal.Quotient.mk J).comp (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of V)).inv.hom)).Flat ∧ Ideal.map b.appTop.hom J = I := by sorry
