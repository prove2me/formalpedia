-- Prove2me | Theorems.hex_7d.hex_a1.Thm_GlobalTheory_MapDescent_maps_descend
-- name    : GlobalTheory.MapDescent.maps_descend
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:52:28.469259+00:00
-- url     : https://prove2.me/theorems/7da1000e-0eb1-5ba1-af5f-744f94671910
-- title:
--   Map Descent: maps descend
-- statement:
--   The Map Descent construction uses the maps descend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGenerators.lean#L125-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGenerators.lean#L125-L217

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_b5.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisibilityLatticeDescendsIntegralExtStatement
import Definitions.hex_97.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenerators
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory.RingChain GlobalTheory.PerfdLat
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.MapDescent

theorem GlobalTheory.MapDescent.maps_descend : ∀ (A B : Type) [CommRing A] [CommRing B] [IsDomain B] [Algebra A B] (h : ℕ) (ϖ : B) (P : Submodule B (Fin h → B)) [Module.Finite B P] [Module.Projective B P] (Lie Om : Type) [AddCommGroup Lie] [Module A Lie] [AddCommGroup Om] [Module A Om] [Module.Finite A Lie] [Module.Finite A Om] [Module.Projective A Om] (j : B ⊗[A] Lie →ₗ[B] Qt P (baseOf ϖ h)) (ρ : B ⊗[A] Om →ₗ[B] Qt P (baseOf ϖ h) ⧸ LinearMap.range j) (S : Set (Om × P)), ϖ ≠ 0 → baseOf ϖ h ≤ P → Function.Surjective ρ → S.Finite → (∀ s ∈ S, ρ (1 ⊗ₜ s.1) = Submodule.Quotient.mk (Submodule.Quotient.mk s.2)) → ∃ T : Set B, T.Finite ∧ ∀ (A' : Type) [CommRing A'] [IsDomain A'] [IsIntegrallyClosed A'] [Algebra A A'] (g : A' →+* B), Function.Injective g → g.IsIntegral → (∀ a, g (algebraMap A A' a) = algebraMap A B a) → T ⊆ Set.range g → ∀ (π' : A') (P' : Submodule A' (Fin h → A')), g π' = ϖ → (∀ x, x ∈ P' ↔ piMap g (Fin h) x ∈ P) → ∀ (Lie' Om' : Type) [AddCommGroup Lie'] [Module A' Lie'] [AddCommGroup Om'] [Module A' Om'] (eL : A' ⊗[A] Lie ≃ₗ[A'] Lie') (eO : A' ⊗[A] Om ≃ₗ[A'] Om'), ∃ (j' : Lie' →ₗ[A'] Qt P' (baseOf π' h)) (ρ' : Om' →ₗ[A'] Qt P' (baseOf π' h) ⧸ LinearMap.range j') (l : Lie' →ₛₗ[g] B ⊗[A] Lie) (m : Om' →ₛₗ[g] B ⊗[A] Om), (∀ y, l (eL (1 ⊗ₜ y)) = 1 ⊗ₜ y) ∧ (∀ w, m (eO (1 ⊗ₜ w)) = 1 ⊗ₜ w) ∧ Function.Surjective ρ' ∧ (∀ (y : Lie') (x : P') (x' : P), x'.1 = piMap g (Fin h) x.1 → j' y = Submodule.Quotient.mk x → j (l y) = Submodule.Quotient.mk x') ∧ (∀ (w : Om') (x : P') (x' : P), x'.1 = piMap g (Fin h) x.1 → ρ' w = Submodule.Quotient.mk (Submodule.Quotient.mk x) → ρ (m w) = Submodule.Quotient.mk (Submodule.Quotient.mk x')) ∧ ∀ s ∈ S, ∃ x : P', piMap g (Fin h) x.1 = s.2.1 ∧ ρ' (eO (1 ⊗ₜ s.1)) = Submodule.Quotient.mk (Submodule.Quotient.mk x) := by sorry
