-- Prove2me | Theorems.hex_54.hex_fe.Thm_GlobalTheory_FockAdj_fock_adjoint_orthogonal_injective
-- name    : GlobalTheory.FockAdj.fock_adjoint_orthogonal_injective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:30:14.898692+00:00
-- url     : https://prove2.me/theorems/54fec99b-902d-573e-b995-81cb305a25cb
-- title:
--   Fock Adj: fock adjoint orthogonal injective
-- statement:
--   The Fock Adj construction uses the fock adjoint orthogonal injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockAdjointOrthogonalInjective.lean#L50-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockAdjointOrthogonalInjective.lean#L50-L59

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_3f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineMatrixKroneckerLeftFactorEqZeroOfIsPC
import Definitions.hex_01.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockAdjointOrthogonalInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockAdj
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
variable {σ : Type} [DecidableEq σ] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ι : MvPolynomial σ ℂ →ₗ[ℂ] H}

theorem GlobalTheory.FockAdj.fock_adjoint_orthogonal_injective :
    ∀ (σ : Type) [DecidableEq σ] (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (ι : MvPolynomial σ ℂ →ₗ[ℂ] H), IsFockIP ι →
      (∀ (i : σ) (P Q : MvPolynomial σ ℂ),
        inner ℂ (ι (X i * P)) (ι Q) = inner ℂ (ι P) (ι (pderiv i Q))) ∧
      (∀ (d e : ℕ) (P Q : MvPolynomial σ ℂ), d ≠ e → P ∈ homog σ d → Q ∈ homog σ e →
        inner ℂ (ι P) (ι Q) = 0) ∧ Function.Injective ι := by sorry
