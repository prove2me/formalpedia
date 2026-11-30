-- Prove2me | Theorems.hex_7d.hex_92.Thm_GlobalTheory_CompanionTheory_CellOff_cellChar_antidiag
-- name    : GlobalTheory.CompanionTheory.CellOff.cellChar_antidiag
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:52:08.45279+00:00
-- url     : https://prove2.me/theorems/7d926110-bcbd-5d1d-963d-d53e15ae0b73
-- title:
--   Cell Off: cell Char antidiag
-- statement:
--   The Cell Off construction uses the cell Char antidiag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CellFunctorNonscalarOffdiag.lean#L194-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CellFunctorNonscalarOffdiag.lean#L194-L219

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_24.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorScalarUniformizer
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_e3.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CellFunctorNonscalarOffdiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix GlobalTheory.CellScalarTwo
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellOff
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {a b : ℕ}

theorem GlobalTheory.CompanionTheory.CellOff.cellChar_antidiag (B : SizeMatrix (Two (Fin a) (Fin b)) (Two (Fin a) (Fin b)))
    (f : ∀ i, (Σ j, Fin (B.1 i j)) ≃ Two (Fin a) (Fin b) i)
    (g : ∀ j, (Σ i, Fin (B.1 i j)) ≃ Two (Fin a) (Fin b) j)
    (h₀ : B.1 false false = 0) (h₁ : B.1 true true = 0) (χ₁ χ₂ : kˣ →* ℂˣ)
    (x : Levi k (Two (Fin a) (Fin b))) (hx : x ∈ relParab k g) :
    cellChar (c := fun i j => Fin (B.1 i j)) f g (twoChar χ₁ χ₂ (Fin a) (Fin b)) ⟨x, hx⟩ =
      χ₁ (GeneralLinearGroup.det (x true)) * χ₂ (GeneralLinearGroup.det (x false)) := by sorry
