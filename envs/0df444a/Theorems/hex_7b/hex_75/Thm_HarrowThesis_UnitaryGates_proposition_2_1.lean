-- Prove2me | Theorems.hex_7b.hex_75.Thm_HarrowThesis_UnitaryGates_proposition_2_1
-- name    : HarrowThesis.UnitaryGates.proposition_2_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T14:39:55.105593+00:00
-- url     : https://prove2.me/theorems/7b75b964-8637-5ff2-802b-221774532d85
-- title:
--   Proposition 2.1 (Schmidt decomposition): normalisation, dimension bound, uniqueness and minimality clauses — companion of the referenced existence clause pureState_schmidt
-- statement:
--   Let $|\psi\rangle\in\mathcal H_A\otimes\mathcal H_B$ be a unit vector and $|\psi\rangle=\sum_{i=1}^m\sqrt{\lambda_i}|\alpha_i\rangle_A|\beta_i\rangle_B$ a Schmidt decomposition ($\lambda_i>0$, $\langle\alpha_i|\alpha_{i'}\rangle=\langle\beta_i|\beta_{i'}\rangle=\delta_{ii'}$). Then (1) $\sum_i\lambda_i=1$; (2) $m\le\min(\dim\mathcal H_A,\dim\mathcal H_B)$; (3) the Schmidt rank $m$ and the coefficients are unique up to ordering: any other Schmidt decomposition of $\psi$ has $m'$ terms with a bijection $\pi:\{1..m\}\to\{1..m'\}$ and $\lambda'_{\pi(i)}=\lambda_i$; (4) for any decomposition $|\psi\rangle=\sum_{i=1}^l|\alpha'_i\rangle|\beta'_i\rangle$ with vectors neither orthogonal nor normalized, $l\ge m$; and (5) the Schmidt number $\mathrm{Sch}(\psi)$ (least such $l$) equals $m$. The existence of a Schmidt decomposition (the first sentence of Proposition 2.1) is the published reference item QAlgorithms.Papers.Independent.Frontier18.P17.pureState_schmidt.
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces H_A, H_B with orthonormal bases; operators and vectors on H_A ⊗ H_B → finite types A, B; vectors A × B → ℂ, matrices indexed by A × B, Kronecker products; reason: every finite-dimensional Hilbert space with a basis is ℂ^X for a finite X; same instances
--   - reading: "the Schmidt rank Sch(U) := m" and "l ≥ Sch(U)" → Sch(ψ) = m and l ≥ m for the state ψ; reason: typo: the proposition concerns the state ψ (the proof writes Sch(ψ) = rank a ≤ l); U is not defined here
--   - encoding: one statement: existence, m ≤ min(dim H_A, dim H_B), uniqueness of m and λ, minimality → the existence clause is the referenced published item pureState_schmidt; this item states every other clause, for every Schmidt decomposition of ψ; reason: Proved results are referenced, never restated (captain brief); together the two items state the whole proposition
--   - encoding: Sch(ψ) defined as the number m of Schmidt terms → schmidtNumber ψ := least number of product terms, with clause (5) stating it equals m; reason: by the minimality clause the two definitions agree; clause (5) makes the agreement part of the statement
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Proposition 2.1, p. 54

import Mathlib
import Definitions.hex_f6.hex_be.Def_HarrowThesis_UnitaryGates_Schmidt

open scoped Matrix ComplexOrder ComplexConjugate Kronecker

namespace HarrowThesis.UnitaryGates

/-- **Proposition 2.1 (Schmidt decomposition)**, Harrow, arXiv:quant-ph/0512255v1, pp. 54–55:
the normalisation, dimension bound, uniqueness and minimality clauses. (The existence clause is
the published `QAlgorithms.Papers.Independent.Frontier18.P17.pureState_schmidt`.) For a unit
vector `|ψ⟩ ∈ H_A ⊗ H_B` and any Schmidt decomposition `|ψ⟩ = Σ_{i=1}^m √λ_i |α_i⟩|β_i⟩`
(`λ_i > 0`, orthonormal `α`, `β`):
1. `Σ_i λ_i = 1`;
2. `m ≤ min(dim H_A, dim H_B)`;
3. the number `m` and the coefficients `λ_i` are unique up to ordering: any other Schmidt
   decomposition has `m′ = m` terms and coefficients `λ′ = λ ∘ π` for a bijection `π`;
4. for any decomposition `|ψ⟩ = Σ_{i=1}^l |α′_i⟩|β′_i⟩` (vectors neither orthogonal nor
   normalized), `l ≥ m`; hence the Schmidt number `Sch(ψ)` (least such `l`) equals `m`. -/
theorem proposition_2_1 {X Y : Type} [Fintype X] [Fintype Y] (ψ : X × Y → ℂ)
    (hψ : IsUnitVec ψ) {m : ℕ} (lam : Fin m → ℝ) (α : Fin m → X → ℂ) (β : Fin m → Y → ℂ)
    (hS : IsSchmidtForm ψ lam α β) :
    ∑ i, lam i = 1 ∧
    m ≤ min (Fintype.card X) (Fintype.card Y) ∧
    (∀ (m' : ℕ) (lam' : Fin m' → ℝ) (α' : Fin m' → X → ℂ) (β' : Fin m' → Y → ℂ),
      IsSchmidtForm ψ lam' α' β' → ∃ π : Fin m ≃ Fin m', ∀ i, lam' (π i) = lam i) ∧
    (∀ (l : ℕ) (α' : Fin l → X → ℂ) (β' : Fin l → Y → ℂ),
      ψ = ∑ i, tensorVec (α' i) (β' i) → m ≤ l) ∧
    schmidtNumber ψ = m := by sorry

end HarrowThesis.UnitaryGates
