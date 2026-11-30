-- Prove2me | Theorems.hex_89.hex_42.Thm_GlobalTheory_CompanionTheory_CellOff_cell_antidiag_case
-- name    : GlobalTheory.CompanionTheory.CellOff.cell_antidiag_case
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:52:20.197191+00:00
-- url     : https://prove2.me/theorems/8942305d-9148-5cb8-b9f0-ed4127316035
-- title:
--   Cell Off: cell antidiag case
-- statement:
--   The Cell Off construction uses the cell antidiag case property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CellFunctorNonscalarOffdiag.lean#L341-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CellFunctorNonscalarOffdiag.lean#L341-L357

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

theorem GlobalTheory.CompanionTheory.CellOff.cell_antidiag_case {W : Type} [AddCommGroup W] [Module ℂ W] (χ₁ χ₂ : kˣ →* ℂˣ)
    (B : SizeMatrix (Two (Fin a) (Fin b)) (Two (Fin a) (Fin b)))
    (f : ∀ i, (Σ j, Fin (B.1 i j)) ≃ Two (Fin a) (Fin b) i)
    (g : ∀ j, (Σ i, Fin (B.1 i j)) ≃ Two (Fin a) (Fin b) j)
    (h₀ : B.1 false false = 0) (h₁ : B.1 true true = 0) (y : GL (Fin a) k)
    (hy : χ₁ (GeneralLinearGroup.det y) ≠ χ₂ (GeneralLinearGroup.det y))
    (ρ : Representation ℂ (Levi k (Two (Fin a) (Fin b))) W)
    (hρ : ∀ y v, ρ y v = ((twoChar χ₁ χ₂ (Fin a) (Fin b) y : ℂˣ) : ℂ) • v)
    (φ : (cellFunctor f g ρ).IntertwiningMap ρ) : φ.toLinearMap = 0 := by sorry
