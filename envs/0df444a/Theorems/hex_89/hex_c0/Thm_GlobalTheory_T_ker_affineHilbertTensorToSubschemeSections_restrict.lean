-- Prove2me | Theorems.hex_89.hex_c0.Thm_GlobalTheory_T_ker_affineHilbertTensorToSubschemeSections_restrict
-- name    : GlobalTheory.T.ker_affineHilbertTensorToSubschemeSections_restrict
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:30:00.612728+00:00
-- url     : https://prove2.me/theorems/89c09621-6858-4af6-a0fb-a2af9484a7c1
-- title:
--   T: ker affine Hilbert Tensor To Subscheme Sections restrict
-- statement:
--   The T construction uses the ker affine Hilbert Tensor To Subscheme Sections restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerAffineHilbertTensorToSubschemeSectionsRestricStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerAffineHilbertTensorToSubschemeSectionsRestricStatement.lean#L8-L9

import Mathlib
import Definitions.hex_4d.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerAffineHilbertTensorToSubschemeSectionsRestric
import Mathlib
import Definitions.hex_56.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfSecAlgTop
import Definitions.hex_ef.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerAffineHilbertTensorToSubschemeSectionsRestricStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ker_affineHilbertTensorToSubschemeSections_restrict : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B] {T : Scheme.{0}} (g : T ⟶ Spec (CommRingCat.of A)) (I : (pullback (GlobalTheory.HilbAff.str A B) g).IdealSheafData) (U V : T.affineOpens) (h : (U : T.Opens) ≤ V), letI := (GlobalTheory.HilbAff.secAlg A g U).toAlgebra; letI := (GlobalTheory.HilbAff.secAlg A g V).toAlgebra; ∃ ρ : Γ(T, V) →ₐ[A] Γ(T, U), ρ.toRingHom = (T.presheaf.map (homOfLE h).op).hom ∧ (RingHom.ker (GlobalTheory.HilbAff.kappa A B g I V)).map (Algebra.TensorProduct.map ρ (AlgHom.id A B)) ≤ RingHom.ker (GlobalTheory.HilbAff.kappa A B g I U) := by sorry
