-- Prove2me | Theorems.hex_a4.hex_b2.Thm_UpperTheory_exists_hermitian_conjugation_of_unitary_tau
-- name    : UpperTheory.exists_hermitian_conjugation_of_unitary_tau
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:20:25.387292+00:00
-- url     : https://prove2.me/theorems/a4b2b8d8-98bb-5830-a85a-d5698f674422
-- title:
--   Upper Theory: exists hermitian conjugation of unitary tau
-- statement:
--   The Upper Theory construction uses the exists hermitian conjugation of unitary tau property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ExistsHermitianConjugationOfUnitaryTau.lean#L206-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ExistsHermitianConjugationOfUnitaryTau.lean#L206-L259

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_a1.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsHermitianConjugationOfUnitaryTau
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Glob Matrix

theorem UpperTheory.exists_hermitian_conjugation_of_unitary_tau :
    ∀ (K : Type) [Field K] [CharZero K] (Δ τ : K), τ ^ 2 - 4 ≠ 0 → ∀ d : EL Δ τ, d * sigL d = ofE Δ (QuadraticAlgebra.omega : Etau K τ) →
        ∀ δ : U3 Δ, HasTau δ τ → ∀ N : Matrix (Fin 3) (Fin 3) (Lsq K Δ), N = ((δ * theta Δ δ : U3 Δ) : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) →
        ∃ B : Matrix (Fin 3) (Fin 3) (Lsq K Δ), B * B.map star = 1 ∧ N * B = B * N.map star ∧
          ∀ w : Fin 3 → Lsq K Δ, B *ᵥ star w = w →
            (N *ᵥ w = w → (δ : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) *ᵥ star w = w) ∧
            (N *ᵥ (N *ᵥ w) = algebraMap K (Lsq K Δ) τ • (N *ᵥ w) - w →
              (δ : Matrix (Fin 3) (Fin 3) (Lsq K Δ)) *ᵥ star w = d.re • w + d.im • (N *ᵥ w)) := by sorry
