-- Prove2me | Theorems.hex_ad.hex_8c.Thm_GlobalTheory_HilbAff_ker_kappa_xI_comap
-- name    : GlobalTheory.HilbAff.ker_kappa_xI_comap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:16:46.653438+00:00
-- url     : https://prove2.me/theorems/ad8cbedd-0067-57e8-9836-e729884bdd77
-- title:
--   Hilb Aff: ker kappa x I comap
-- statement:
--   The Hilb Aff construction uses the ker kappa x I comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerAffineHilbertTensorPullbackEqMap.lean#L13-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerAffineHilbertTensorPullbackEqMap.lean#L13-L32

import Mathlib
import Definitions.hex_56.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfSecAlgTop
import Definitions.hex_27.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaApplyEq
import Definitions.hex_35.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionTensorPullbackRingHomBijectiveStatement
import Definitions.hex_3c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealSheafComapIdealAffineOpenOfIsAffineStatement
import Definitions.hex_fb.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertIdealSheafOfQuotientIdealTopStatement
import Definitions.hex_ef.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertBaseChangeAppLECompSpecTensorStatement
import Definitions.hex_80.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerAffineHilbertTensorPullbackEqMap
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
open GlobalTheory GlobalTheory.HilbAff

theorem GlobalTheory.HilbAff.ker_kappa_xI_comap : ∀ (A B C : Type) [CommRing A] [CommRing B] [Algebra A B] [CommRing C] [Algebra A C] (J : Ideal (C ⊗[A] B)) (Z : Scheme.{0}) (h : Z ⟶ Spec (CommRingCat.of C)) (U : Z.affineOpens), letI := (GlobalTheory.HilbAff.secAlg A (h ≫ Spec.map (CommRingCat.ofHom (algebraMap A C))) U).toAlgebra; ∃ φ : C →ₐ[A] Γ(Z, U), φ.toRingHom = GlobalTheory.HilbAff.secAlg C h U ∧ RingHom.ker (GlobalTheory.HilbAff.kappa A B (h ≫ Spec.map (CommRingCat.ofHom (algebraMap A C))) ((GlobalTheory.HilbAff.xI A B C J).comap (GlobalTheory.HilbAff.bc A B (Spec.map (CommRingCat.ofHom (algebraMap A C))) h)) U) = J.map (Algebra.TensorProduct.map φ (AlgHom.id A B)) := by sorry
