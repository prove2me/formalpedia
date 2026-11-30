-- Prove2me | Theorems.hex_76.hex_7c.Thm_GlobalTheory_HilbAff_IdealDet_theta_tmul
-- name    : GlobalTheory.HilbAff.IdealDet.theta_tmul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:47:15.473338+00:00
-- url     : https://prove2.me/theorems/767cec12-88dd-5037-b1ee-f1e9b29dbf37
-- title:
--   Ideal Det: theta tmul
-- statement:
--   The Ideal Det construction uses the theta tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealSheafEqOfKerTensorToSubschemeSections.lean#L45-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealSheafEqOfKerTensorToSubschemeSections.lean#L45-L53

import Mathlib
import Definitions.hex_56.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfSecAlgTop
import Definitions.hex_7b.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_Affine
import Definitions.hex_be.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealSheafEqOfKerTensorToSubschemeSections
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
noncomputable section
open GlobalTheory GlobalTheory.HilbAff GlobalTheory.HilbAff.IdealDet
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]

theorem GlobalTheory.HilbAff.IdealDet.theta_tmul {T : Scheme.{0}} (g : T ⟶ Spec (CommRingCat.of A)) (U : T.Opens) (c : Γ(T, U)) (b : B) :
    letI := (secAlg A g U).toAlgebra
    theta A B g U (c ⊗ₜ[A] b) = ((pullback.snd (str A B) g).app U).hom c *
      ((pullback.fst (str A B) g).appLE ⊤ ((pullback.snd (str A B) g) ⁻¹ᵁ U) (by simp)).hom
        ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom b) := by sorry
