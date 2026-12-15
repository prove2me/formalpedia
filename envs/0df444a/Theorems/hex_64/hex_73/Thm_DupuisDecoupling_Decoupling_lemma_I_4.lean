-- Prove2me | Theorems.hex_64.hex_73.Thm_DupuisDecoupling_Decoupling_lemma_I_4
-- name    : DupuisDecoupling.Decoupling.lemma_I_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T12:05:15.38941+00:00
-- url     : https://prove2.me/theorems/6473ee78-c6b1-55df-865c-b0bfe1862eba
-- title:
--   Lemma I.4 — $\|\psi-\varphi\|_1\le2\||\psi\rangle-|\varphi\rangle\|_2$ for unit vectors
-- statement:
--   For normalized vectors $|\psi\rangle,|\varphi\rangle\in A$, $\|\psi-\varphi\|_1\le2\,\||\psi\rangle-|\varphi\rangle\|_2$, where $\psi=|\psi\rangle\langle\psi|$.
--
--   Differences from the source: none.
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Lemma I.4, p. xv

import Mathlib
import Definitions.hex_3f.hex_33.Def_DupuisDecoupling_Decoupling_Entropies
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

set_option autoImplicit false

namespace DupuisDecoupling.Decoupling

/-- **Lemma I.4** (p. xv). For normalized vectors `|ψ⟩, |φ⟩ ∈ A`,
`‖ψ − φ‖₁ ⩽ 2 ‖|ψ⟩ − |φ⟩‖₂`. -/
theorem lemma_I_4 {A : Type} [Fintype A] [DecidableEq A] (ψ φ : A → ℂ)
    (hψ : vecNorm ψ = 1) (hφ : vecNorm φ = 1) :
    WildeQIT.traceNorm (proj ψ - proj φ) ≤ 2 * vecNorm (ψ - φ) := by sorry

end DupuisDecoupling.Decoupling
