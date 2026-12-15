-- Prove2me | Theorems.hex_68.hex_5a.Thm_DupuisDecoupling_Decoupling_lemma_2_3
-- name    : DupuisDecoupling.Decoupling.lemma_2_3
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-09T12:05:12.358244+00:00
-- url     : https://prove2.me/theorems/685af9a0-6247-55d3-9698-1ee6a938f2d5
-- title:
--   Lemma 2.3 — $H_{\min}(A|B)_\rho\le H_2(A|B)_\rho$ on $\mathrm{Pos}(A\otimes B)$
-- statement:
--   For every positive semidefinite $\rho^{AB}$, $H_{\min}(A|B)_\rho\le H_2(A|B)_\rho$ (both in the extended reals).
--
--   Differences from the source:
--   - encoding: H_min(A|B)_ρ = −log min{Tr σ^B : σ^B ∈ Pos(B), ρ ≤ I^A ⊗ σ^B} (Definition 2.10) → published LeftoverQKD.minEntropy, sup{λ : ρ ≤ 2^{−λ} I^A ⊗ σ^B, σ^B a density operator}; reason: the two expressions are equal on Pos(A⊗B) for nonempty B (normalize the minimizer); EReal with +∞ at ρ = 0
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Lemma 2.3, p. 17

import Mathlib
import Definitions.hex_3f.hex_33.Def_DupuisDecoupling_Decoupling_Entropies
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

set_option autoImplicit false

namespace DupuisDecoupling.Decoupling

/-- **Lemma 2.3** (p. 17). For every `ρ^{AB} ∈ Pos(A ⊗ B)`, `H_min(A|B)_ρ ⩽ H₂(A|B)_ρ`
(published conditional min-entropy of Definition 2.10, `EReal`-valued). -/
theorem lemma_2_3 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : ρ.PosSemidef) :
    LeftoverQKD.minEntropy ρ ≤ H2 ρ := by sorry

end DupuisDecoupling.Decoupling
