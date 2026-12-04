-- Prove2me | Theorems.hex_71.hex_9e.Thm_GlobalTheory_PerfdLat_projective_range_of_comp_eq_smul
-- name    : GlobalTheory.PerfdLat.projective_range_of_comp_eq_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:38:25.45826+00:00
-- url     : https://prove2.me/theorems/719e8604-5555-5ea9-8a19-873f49d68f75
-- title:
--   Perfd Lat: projective range of comp eq smul
-- statement:
--   The Perfd Lat construction uses the projective range of comp eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveRangeOfCompEqSmul.lean#L36-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveRangeOfCompEqSmul.lean#L36-L67

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_8b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveRangeOfCompEqSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector TensorProduct
open GlobalTheory GlobalTheory.PerfdLat
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published
open scoped Pointwise

theorem GlobalTheory.PerfdLat.projective_range_of_comp_eq_smul {A R M : Type} [CommRing A] [CommRing R] [AddCommGroup M] [Module A M]
    [Module.Finite A M] [Module.Projective A M] {h : ℕ} (hr : ∀ q, Module.rankAtStalk (R := A) M q = h)
    (u : (Fin h → A) →ₗ[A] M) (w : M →ₗ[A] Fin h → A) {a : A} (ψ : A →+* R) [RingHomSurjective ψ]
    (ha : IsSMulRegular R (ψ a)) (hc : ∀ x, w (u x) = a • x) :
    Module.Projective R (LinearMap.range ((piMap ψ _).comp w)) ∧
      Module.Finite R (LinearMap.range ((piMap ψ _).comp w)) := by sorry
