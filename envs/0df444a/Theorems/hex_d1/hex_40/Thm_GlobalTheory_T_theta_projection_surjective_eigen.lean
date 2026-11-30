-- Prove2me | Theorems.hex_d1.hex_40.Thm_GlobalTheory_T_theta_projection_surjective_eigen
-- name    : GlobalTheory.T.theta_projection_surjective_eigen
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:28:02.942835+00:00
-- url     : https://prove2.me/theorems/d140e525-07d8-478b-93c6-b3298355123e
-- title:
--   T: theta projection surjective eigen
-- statement:
--   The T construction uses the theta projection surjective eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaProjectionSurjectiveEigenStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaProjectionSurjectiveEigenStatement.lean#L7-L8

import Mathlib
import Definitions.hex_ac.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaProjectionSurjectiveEigen
import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_c4.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaProjectionSurjectiveEigenStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.theta_projection_surjective_eigen : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] (C : Type) [Field C] [Algebra O C] (Λ : Type) [CommRing Λ] [Algebra ℤ_[p] Λ] (N h : ℕ) (σ : Λ →+* O) (f : RL p O Λ →+* O) (ρ : Λ → Matrix (Fin h) (Fin h) (Ainf p O)) (e : (Fin N → RL p O Λ) ≃ₗ[Ainf p O] (Fin h → Ainf p O)) (π : (Fin h → C) →ₗ[C] (Fin N → C)), Function.Injective (algebraMap O C) → Function.Surjective (WittVector.fontaineTheta O p) → Function.Surjective f → IsTheta σ f → IsFrame ρ e → IsProj C e f π → (⨆ s : Λ →+* O, eig C (fun l => (ρ l).map (WittVector.fontaineTheta O p)) s) = ⊤ → Module.finrank C (eig C (fun l => (ρ l).map (WittVector.fontaineTheta O p)) σ) = N → ∃ q : eig C (fun l => (ρ l).map (WittVector.fontaineTheta O p)) σ ≃ₗ[C] (Fin N → C), (∀ x, q x = π x) ∧ ∀ x, x ∈ quotLattice C (fun l => (ρ l).map (WittVector.fontaineTheta O p)) σ ↔ ∀ i, q x i ∈ (algebraMap O C).range := by sorry
