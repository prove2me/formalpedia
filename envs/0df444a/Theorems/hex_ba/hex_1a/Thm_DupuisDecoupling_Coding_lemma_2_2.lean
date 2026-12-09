-- Prove2me | Theorems.hex_ba.hex_1a.Thm_DupuisDecoupling_Coding_lemma_2_2
-- name    : DupuisDecoupling.Coding.lemma_2_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T12:51:33.13606+00:00
-- url     : https://prove2.me/theorems/ba1a77f4-f8d7-583c-8df9-46c35f42be0e
-- title:
--   Lemma 2.2 (Fuchs-van de Graaf inequalities): $1-\frac12\|\rho-\sigma\|_1\le F\le\sqrt{1-\frac14\|\rho-\sigma\|_1^2}$ and $\frac12\|\rho-\sigma\|_1\le d_F\le\sqrt{\|\rho-\sigma\|_1}$
-- statement:
--   Let $\rho,\sigma\in D(A)$ be density operators on $A$. Then
--   $$1-\tfrac12\|\rho-\sigma\|_1\le F(\rho,\sigma)\le\sqrt{1-\tfrac14\|\rho-\sigma\|_1^2},$$
--   and
--   $$\tfrac12\|\rho-\sigma\|_1\le d_F(\rho,\sigma)\le\sqrt{\|\rho-\sigma\|_1},$$
--   where $F(\rho,\sigma)=\|\sqrt\rho\sqrt\sigma\|_1$ and $d_F=\sqrt{1-F^2}$; the trace norm is unhalved. Both chains are stated.
--
--   Differences from the source: none.
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Lemma 2.2, p. 12

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_30.hex_67.Def_WildeQIT_fidelity
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_e4.hex_96.Def_DupuisDecoupling_Coding_Entropy

/-!
Dupuis, *The decoupling approach to quantum information theory*, arXiv:1004.1641v1, Lemma 2.2,
p. 12 (PDF 24).

"Lemma 2.2 (Fuchs-van de Graaf inequalities). Let ρ ∈ D(A) and σ ∈ D(A) be density operators on
A. Then, 1 − ½‖ρ − σ‖₁ ⩽ F(ρ, σ) ⩽ √(1 − ¼‖ρ − σ‖₁²). This implies that
½‖ρ − σ‖₁ ⩽ d_F(ρ, σ) ⩽ √‖ρ − σ‖₁."
-/

namespace DupuisDecoupling.Coding

/-- **Lemma 2.2 (Fuchs-van de Graaf).** For density operators `ρ, σ` on `A`, with
`F(ρ, σ) = ‖√ρ√σ‖₁` and `d_F = √(1 − F²)`: both chains of inequalities. -/
theorem lemma_2_2 {a : Type} [Fintype a] [DecidableEq a] (ρ σ : Matrix a a ℂ)
    (hρ : WildeQIT.IsDensityOperator ρ) (hσ : WildeQIT.IsDensityOperator σ) :
    (1 - WildeQIT.traceNorm (ρ - σ) / 2 ≤ WildeQIT.rootFidelity ρ σ ∧
      WildeQIT.rootFidelity ρ σ ≤ Real.sqrt (1 - WildeQIT.traceNorm (ρ - σ) ^ 2 / 4)) ∧
    (WildeQIT.traceNorm (ρ - σ) / 2 ≤ fidDist ρ σ ∧
      fidDist ρ σ ≤ Real.sqrt (WildeQIT.traceNorm (ρ - σ))) := by sorry

end DupuisDecoupling.Coding
