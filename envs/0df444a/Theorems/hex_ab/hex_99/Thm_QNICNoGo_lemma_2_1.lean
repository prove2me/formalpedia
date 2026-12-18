-- Prove2me | Theorems.hex_ab.hex_99.Thm_QNICNoGo_lemma_2_1
-- name    : QNICNoGo.lemma_2_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:43:19.9275+00:00
-- url     : https://prove2.me/theorems/ab993db9-85cd-5df7-ac8d-1bc10622d326
-- title:
--   Lemma 2.1: alternating-projection bound $\frac{2}{3\sqrt3}$
-- statement:
--   Let $\Pi_1,\Pi_2$ be orthogonal projectors, $0\le M\le1$ an operator commuting with $\Pi_1$, and $\rho$ a density matrix with $\Pi_2\rho\Pi_2=\rho$. Then
--   $$\mathrm{Tr}[M\Pi_1\rho\Pi_1]-\mathrm{Tr}[M\Pi_2\Pi_1\rho\Pi_1\Pi_2]\le\frac{2}{3\sqrt3}.$$
--   The bound controls how much acceptance weight is lost when a state is projected back onto a subspace after a projective test; it gives the constant $\kappa^*=1-\frac{2}{3\sqrt3}$ of Theorem 1 via Claim 5.5.
--
--   Differences from the source:
--   - encoding: traces of the operators in the statement (real numbers) → real parts of the complex traces; reason: the traces in question are traces of products of positive operators, hence real; same values
-- source:
--   Spooner, Tromanhauser, On Removing Interaction from Quantum Proofs, arXiv:2609.38387v1, Lemma 2.1, p. 8

import Definitions.hex_1b.hex_fb.Def_QNICNoGo_Linear

set_option autoImplicit false

open scoped Matrix ComplexOrder

namespace QNICNoGo

/-- **Lemma 2.1** (p. 8). Let `Π₁, Π₂` be orthogonal projectors, `0 ≤ M ≤ 1` commute with `Π₁`, and
`ρ` a density matrix with `Π₂ρΠ₂ = ρ`. Then `Tr[MΠ₁ρΠ₁] − Tr[MΠ₂Π₁ρΠ₁Π₂] ≤ 2/(3√3)`. -/
theorem lemma_2_1 {a : Type} [Fintype a] [DecidableEq a] (P₁ P₂ M ρ : Matrix a a ℂ)
    (hP₁ : IsProj P₁) (hP₂ : IsProj P₂) (hM : IsEffect M) (hcomm : M * P₁ = P₁ * M)
    (hρ : IsDensity ρ) (hρP₂ : P₂ * ρ * P₂ = ρ) :
    (M * P₁ * ρ * P₁).trace.re - (M * P₂ * P₁ * ρ * P₁ * P₂).trace.re ≤ 2 / (3 * Real.sqrt 3) := by sorry

end QNICNoGo
