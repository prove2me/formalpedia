-- Prove2me | Theorems.hex_c6.hex_d3.Thm_GlobalTheory_DetInv_projEigenspaceEquiv
-- name    : GlobalTheory.DetInv.projEigenspaceEquiv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:40:36.198661+00:00
-- url     : https://prove2.me/theorems/c6d330a1-94e8-4dce-83fb-7e8f4f8460fb
-- title:
--   Det Inv: proj Eigenspace Equiv
-- statement:
--   The Det Inv construction uses the proj Eigenspace Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaProjectionSurjectiveEigen.lean#L8-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaProjectionSurjectiveEigen.lean#L8-L97

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_93.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaProjectionEigenImageStatement
import Definitions.hex_ac.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaProjectionSurjectiveEigen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv

theorem GlobalTheory.DetInv.projEigenspaceEquiv (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (Ideal.span {(p : O)}) O] (C : Type) [Field C] [Algebra O C] (Λ : Type)
    [CommRing Λ] [Algebra ℤ_[p] Λ] (N h : ℕ) (σ : Λ →+* O) (f : RL p O Λ →+* O)
    (ρ : Λ → Matrix (Fin h) (Fin h) (Ainf p O))
    (e : (Fin N → RL p O Λ) ≃ₗ[Ainf p O] (Fin h → Ainf p O))
    (π : (Fin h → C) →ₗ[C] (Fin N → C)) :
    Function.Injective (algebraMap O C) → Function.Surjective (WittVector.fontaineTheta O p) →
    Function.Surjective f → IsTheta σ f → IsFrame ρ e → IsProj C e f π →
    (⨆ s : Λ →+* O, eig C (fun l => (ρ l).map (WittVector.fontaineTheta O p)) s) = ⊤ →
    Module.finrank C (eig C (fun l => (ρ l).map (WittVector.fontaineTheta O p)) σ) = N →
    ∃ q : eig C (fun l => (ρ l).map (WittVector.fontaineTheta O p)) σ ≃ₗ[C] (Fin N → C),
      (∀ x, q x = π x) ∧ ∀ x, x ∈ quotLattice C (fun l => (ρ l).map (WittVector.fontaineTheta O p)) σ ↔
        ∀ i, q x i ∈ (algebraMap O C).range := by sorry
