-- Prove2me | Theorems.hex_76.hex_09.Thm_UpperTheory_Cb_ConeDifferentials_eq_on_sup
-- name    : UpperTheory.Cb.ConeDifferentials.eq_on_sup
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:58:44.685701+00:00
-- url     : https://prove2.me/theorems/7609ed15-4bdb-5d26-8ac9-5d1bf1471d75
-- title:
--   Cone Differentials: eq on sup
-- statement:
--   The Cone Differentials construction uses the eq on sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean#L170-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean#L170-L184

import Mathlib
import Definitions.hex_83.hex_c0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugInjPf
import Definitions.hex_3a.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_HocolimAugmentationInjectiveOfPurityInputs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.CohomologicalPurity.TubeCut
open UpperTheory UpperTheory.Cb UpperTheory.Cb.ConeDifferentials
variable {R : Type} [CommRing R]
variable {R : Type} [CommRing R]

theorem UpperTheory.Cb.ConeDifferentials.eq_on_sup {E : Spc} {n : ℕ} {T : Scheme.{0}ᵒᵖ} {M : Type*} [AddCommGroup M] [Module (ULift.{1} R) M]
    (A B : (((chainsP R).obj E).X n).obj T →ₗ[ULift.{1} R] M) {G : Set (Sx E n T)}
    (h : ∀ s ∈ G, A (gen E n T s) = B (gen E n T s)) (z : (((chainsP R).obj E).X n).obj T)
    (hz : Sup E n T z G) : A z = B z := by sorry
