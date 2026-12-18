-- Prove2me | Theorems.hex_64.hex_32.Thm_SubsysComplexity_Moments_eq_C13_C14
-- name    : SubsysComplexity.Moments.eq_C13_C14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:28.851488+00:00
-- url     : https://prove2.me/theorems/6432765c-c75d-558d-abfd-c5885ff9638d
-- title:
--   Eqs. (C.13)–(C.14) (corrected: $\delta\le1$ in the first implication) — from trace distance to the overlap $\operatorname{tr}(\rho\sigma)$
-- statement:
--   Let $\rho=\operatorname{tr}_B|\varphi\rangle\langle\varphi|$ be the reduced state on $A$ of a pure state $|\varphi\rangle\in\mathbb C^{D_A}\otimes\mathbb C^{D_B}$ with $D_B\le D_A$, let $\sigma$ be a density matrix on $A$, and let $\delta\in\mathbb R$. With $D$ the trace distance and $F$ the fidelity of Eq. (C.11):
--
--   1. if $\delta\le1$ and $D(\rho,\sigma)\le\delta$ then $F(\rho,\sigma)\ge(1-\delta)^2$;
--   2. if $F(\rho,\sigma)\ge(1-\delta)^2$ then $D_B\operatorname{tr}(\rho\sigma)\ge(1-\delta)^2$;
--   3. and 4. (Eq. (C.14))
--   $$F(\rho,\sigma)=\|\sqrt\rho\sqrt\sigma\|_1^2\le\operatorname{rank}(\sqrt\rho\sqrt\sigma)\,\|\sqrt\rho\sqrt\sigma\|_2^2\le D_B\operatorname{tr}(\rho\sigma).$$
--
--   These implications turn closeness in trace distance into a lower bound on the overlap $\operatorname{tr}(\rho\sigma)$, which is the random variable whose moments Proposition 1 bounds; the factor $D_B$ is the bound on the rank of a reduced state when $B$ is the smaller subsystem.
--
--   **Formalization Note** The paper's $\rho=\operatorname{tr}_B(U|\psi\rangle\langle\psi|U^\dagger)$ is written as $\operatorname{tr}_B|\varphi\rangle\langle\varphi|$ with $|\varphi\rangle=U|\psi\rangle$; every unit vector is of this form.
--
--   Differences from the source:
--   - correction: 'Should the trace distance be less than δ … D(ρ,σ) ≤ δ ⟹ F(ρ,σ) ≥ (1−δ)²' with δ unrestricted → premise δ ≤ 1 added to the first implication only (the second implication and (C.14) hold for every δ and keep it unrestricted); reason: for δ > 1 the first implication is false: ρ = |0⟩⟨0| (marginal of |0⟩|0⟩), σ = |1⟩⟨1|, δ = 3 give D = 1 ≤ δ but F = 0 < 4 = (1−δ)²; the paper derives it from 1 − √F ≤ D, which yields √F ≥ 1 − δ ≥ 0 only for δ ≤ 1, and uses δ as a small accuracy (Definition 4). See DISPROOF.md
--   - correction: side remark 'rank(ρ) = min{D_A, D_B} = D_B for D_B ≤ D_A' → not asserted; conjunct 4 needs only rank(√ρ√σ) ≤ D_B; reason: a product pure state gives rank(ρ) = 1, so only rank(ρ) ≤ min{D_A, D_B} holds; the claim (C.14) uses only the inequality and is unchanged
--   - generalization: qubit subsystems: D_A = 2^{n_A}, D_B = 2^{n_B} (q = 2), A a subset of the n qubits → arbitrary finite bases ιA, ιB with D_A = card ιA, D_B = card ιB and the whole system indexed by ιA × ιB; reason: only the tensor structure C^D = C^{D_A} ⊗ C^{D_B} is used; the qubit case is ιA = (Fin n_A → Fin 2), ιB = (Fin n_B → Fin 2) after a fixed relabelling of qubits
--   - encoding: ρ = tr_B(U|ψ⟩⟨ψ|U†) → ρ = tr_B|φ⟩⟨φ| for a unit vector φ; reason: the vectors U|ψ⟩ are exactly the unit vectors; same set of ρ
--   - encoding: tr(ρσ) → the real part (ρσ).trace.re; reason: tr(ρσ) is real for Hermitian ρ, σ; same values
-- source:
--   Y. Fan, N. Hunter-Jones, A. Karch, S. Mittal, Sharp Transitions for Subsystem Complexity, arXiv:2510.18832v2, p. 41, Eqs. (C.13)-(C.14)

import Mathlib
import Definitions.hex_74.hex_9d.Def_SubsysComplexity_Moments_States

noncomputable section

namespace SubsysComplexity.Moments

open Matrix
open scoped Matrix ComplexOrder MatrixOrder

/-- **Eqs. (C.13)–(C.14)** (arXiv:2510.18832v2, p. 41). Let `ρ = tr_B |φ⟩⟨φ|` be the `A`-marginal
of a pure state `|φ⟩` on `A ⊗ B` with `D_B ≤ D_A`, and let `σ` be a state on `A`. Then
1. `D(ρ, σ) ≤ δ ⟹ F(ρ, σ) ≥ (1 − δ)²` for `δ ≤ 1` (corrected: false for `δ > 1`),
2. `F(ρ, σ) ≥ (1 − δ)² ⟹ D_B tr(ρσ) ≥ (1 − δ)²`,
3. `F(ρ, σ) ≤ rank(√ρ√σ) ‖√ρ√σ‖₂²`,
4. `rank(√ρ√σ) ‖√ρ√σ‖₂² ≤ D_B tr(ρσ)`. -/
theorem eq_C13_C14 {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (hdim : Fintype.card ιB ≤ Fintype.card ιA)
    (φ : EuclideanSpace ℂ (ιA × ιB)) (hφ : ‖φ‖ = 1)
    (σ : Matrix ιA ιA ℂ) (hσ : IsDensity σ) (δ : ℝ) :
    let ρ := ptraceB (pureProj φ)
    (δ ≤ 1 → traceDistance ρ σ ≤ δ → (1 - δ) ^ 2 ≤ fidelity ρ σ) ∧
    ((1 - δ) ^ 2 ≤ fidelity ρ σ → (1 - δ) ^ 2 ≤ (Fintype.card ιB : ℝ) * overlap ρ σ) ∧
    fidelity ρ σ ≤ ((CFC.sqrt ρ * CFC.sqrt σ).rank : ℝ) * hsNorm (CFC.sqrt ρ * CFC.sqrt σ) ^ 2 ∧
    ((CFC.sqrt ρ * CFC.sqrt σ).rank : ℝ) * hsNorm (CFC.sqrt ρ * CFC.sqrt σ) ^ 2 ≤
      (Fintype.card ιB : ℝ) * overlap ρ σ := by sorry

end SubsysComplexity.Moments
