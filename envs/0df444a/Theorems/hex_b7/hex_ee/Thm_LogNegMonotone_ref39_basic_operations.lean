-- Prove2me | Theorems.hex_b7.hex_ee.Thm_LogNegMonotone_ref39_basic_operations
-- name    : LogNegMonotone.ref39_basic_operations
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:07.016525+00:00
-- url     : https://prove2.me/theorems/b7ee60a7-4174-5100-97e7-596fa91bbf84
-- title:
--   Ref. [39] i)–iv) — $\|\rho^\Gamma\|_1$ does not increase under the basic LOCC operations (corrected: i) same nonzero eigenvalues)
-- statement:
--   Let $A,B,C,I$ be finite sets, $\Gamma$ the partial transpose on Alice's side, and $\rho$ a density matrix.
--
--   **i)** For every unit vector $|\varphi\rangle\in\mathbb C^C$ and every density matrix $\rho$ on $A\otimes B$, let $\rho'$ be $|\varphi\rangle\langle\varphi|\otimes\rho$ on $(C\otimes A)\otimes B$ (ancilla held by Alice, so $\Gamma$ also transposes $C$), or $\rho\otimes|\varphi\rangle\langle\varphi|$ on $A\otimes(B\otimes C)$ (ancilla held by Bob). Then
--   $$\chi_{\rho'^\Gamma}(x)=x^{(|C|-1)|A||B|}\,\chi_{\rho^\Gamma}(x),$$
--   so $\rho'^\Gamma$ has the same nonzero eigenvalues as $\rho^\Gamma$, with multiplicities. Hence $\|\rho'^\Gamma\|_1=\|\rho^\Gamma\|_1$.
--
--   **ii)** For a unitary $U$ of Alice or a unitary $V$ of Bob, $((U\otimes 1)\rho(U\otimes1)^\dagger)^\Gamma$ and $((1\otimes V)\rho(1\otimes V)^\dagger)^\Gamma$ have the same characteristic polynomial (spectrum with multiplicities) as $\rho^\Gamma$.
--
--   **iii)** Let $(P^A_i)_{i\in I}$ and $(P^B_i)_{i\in I}$ be orthogonal projectors (Hermitian idempotents) on $\mathbb C^A$ and $\mathbb C^B$, and suppose $(P^A_i\otimes P^B_i)(P^A_j\otimes P^B_j)=0$ for $i\ne j$. Put $Q_i=P^A_i\otimes P^B_i$. Then
--   $$\sum_i\|(Q_i\rho Q_i)^\Gamma\|_1=\Big\|\Big(\sum_iQ_i\rho Q_i\Big)^\Gamma\Big\|_1\le\|\rho^\Gamma\|_1 .$$
--
--   **iv)** For a density matrix $\rho$ on $(C\otimes A)\otimes B$ (ancilla $C$ held by Alice, $\Gamma$ on $C\otimes A$), $\|(\operatorname{tr}_C\rho)^\Gamma\|_1\le\|\rho^\Gamma\|_1$. The same holds for $\rho$ on $A\otimes(B\otimes C)$ (ancilla held by Bob, $\Gamma$ on $A$).
--
--   Differences from the source:
--   - correction: i) 'The eigenvalues of ρ^Γ are the same as those of (|0⟩⟨0| ⊗ ρ)^Γ' → the nonzero eigenvalues agree with multiplicities: charpoly((|φ⟩⟨φ| ⊗ ρ)^Γ) = X^((|C|−1)|A||B|) · charpoly(ρ^Γ), and the trace norms are equal; reason: as multisets the printed claim is false whenever |C| ≥ 2: for one-dimensional A, B and ρ = (1), ρ^Γ has eigenvalues {1} and (|0⟩⟨0| ⊗ ρ)^Γ = |0⟩⟨0| has {1, 0}; the extra eigenvalues are zeros, and the footnote uses the claim only to conclude that ||ρ^Γ||_1 (the negativity) is unchanged
--   - reading: i) the ancilla state |0⟩ on an unspecified party → any unit vector φ, appended either on Alice's side (Γ then also transposes the ancilla) or on Bob's side; reason: the list item i) is 'appending a local ancilla in a pure state', so |0⟩ names an arbitrary pure state, and either party may append an ancilla
--   - encoding: i), ii) 'eigenvalues are the same', 'leave the spectrum invariant' → equality of characteristic polynomials (up to the factor of extra zeros in i)); reason: the characteristic polynomial determines the eigenvalues with multiplicities
--   - correction: iii) the first line of the chain conjugates ρ^Γ by P_i^A ⊗ (P_i^B)^Γ → the claim is stated through its outer terms Σ_i ||((P_i^A⊗P_i^B) ρ (P_i^A⊗P_i^B))^Γ||_1 = ||(Σ_i (P_i^A⊗P_i^B) ρ (P_i^A⊗P_i^B))^Γ||_1 ≤ ||ρ^Γ||_1, without the intermediate operator; reason: notation slip: Γ acts on A, so ((P^A⊗P^B) ρ (P^A⊗P^B))^Γ = ((P^A)^T⊗P^B) ρ^Γ ((P^A)^T⊗P^B); the printed (P^B)^Γ is meaningless for a local operator of B; the chain's conclusion is as printed
--   - generalization: iii) mutually orthogonal local projectors {P_i^A} and {P_i^B} → projectors P_i^A, P_i^B whose products satisfy (P_i^A⊗P_i^B)(P_j^A⊗P_j^B) = 0 for i ≠ j; completeness Σ_i P_i = 1 not assumed; reason: the pinching inequality the footnote cites needs only that the operators (P_i^A)^T⊗P_i^B are mutually orthogonal projectors, which follows from the product condition; orthogonality within each family implies it, and it also covers a measurement by one party alone (P_i^A = 1); the paper does not assume completeness either
--   - correction: iv) the printed chain writes P^C_1 for P^C_i, ρ^Γ_i for ρ^Γ, and ρ_{(AC)B} vs ρ^Γ_{(CA)B} → ||(tr_C ρ)^Γ||_1 ≤ ||ρ^{Γ_{CA}}||_1 for ρ on (C⊗A)⊗B; reason: index typos; the first and last terms of the chain fix the claim
--   - reading: iv) an ancilla system C transposed with A (Γ_{(CA)B}) → both an ancilla held by Alice (Γ on C⊗A) and one held by Bob (Γ on A only); reason: 'iv) Tracing out of ancillas' covers the ancillas of either party; the footnote writes out Alice's case
-- source:
--   arXiv:quant-ph/0505071v2, Ref. [39]: ||ρ^Γ||_1 does not increase under the basic operations i)-iv) (p. 4)

import Mathlib
import Definitions.hex_14.hex_6d.Def_LogNegMonotone_Operations

open scoped Matrix ComplexOrder Kronecker

noncomputable section

namespace LogNegMonotone

open QAlgorithms QAlgorithms.Entanglement

/-- arXiv:quant-ph/0505071v2, Ref. [39] (footnote, p. 4): `‖ρ^Γ‖₁` (`Γ` the partial transpose on
Alice's side) does not increase under the four basic operations from which LOCC is built.
For density matrices `ρ`:
* i) appending a local ancilla `C` in any pure state `|φ⟩`, on Alice's or on Bob's side, keeps the
  nonzero eigenvalues of `ρ^Γ` with their multiplicities (the characteristic polynomial only gains
  the factor `X^((|C|-1)|A||B|)` of the extra zero eigenvalues), hence keeps `‖ρ^Γ‖₁`;
* ii) a unitary of Alice or of Bob leaves the spectrum of `ρ^Γ` invariant;
* iii) for projectors `P_i^A`, `P_i^B` (same finite index set) whose local products
  `P_i^A ⊗ P_i^B` are mutually orthogonal, `Σ_i ‖((P_i^A⊗P_i^B) ρ (P_i^A⊗P_i^B))^Γ‖₁
  = ‖(Σ_i (P_i^A⊗P_i^B) ρ (P_i^A⊗P_i^B))^Γ‖₁ ≤ ‖ρ^Γ‖₁`;
* iv) tracing out an ancilla `C` held by Alice (`Γ` on `C ⊗ A`) or by Bob does not increase
  `‖ρ^Γ‖₁`. -/
theorem ref39_basic_operations {A B C ι : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype C] [DecidableEq C] [Fintype ι] :
    -- i) pure local ancilla on Alice's side
    (∀ (φ : C → ℂ), ∑ c, star (φ c) * φ c = 1 → ∀ ρ : Matrix (A × B) (A × B) ℂ,
      IsDensityMatrix ρ →
        (partialTransposeFirst (appendAncillaA φ ρ)).charpoly =
            Polynomial.X ^ ((Fintype.card C - 1) * (Fintype.card A * Fintype.card B)) *
              (partialTransposeFirst ρ).charpoly ∧
          traceNorm (partialTransposeFirst (appendAncillaA φ ρ)) =
            traceNorm (partialTransposeFirst ρ)) ∧
    -- i) pure local ancilla on Bob's side
    (∀ (φ : C → ℂ), ∑ c, star (φ c) * φ c = 1 → ∀ ρ : Matrix (A × B) (A × B) ℂ,
      IsDensityMatrix ρ →
        (partialTransposeFirst (appendAncillaB φ ρ)).charpoly =
            Polynomial.X ^ ((Fintype.card C - 1) * (Fintype.card A * Fintype.card B)) *
              (partialTransposeFirst ρ).charpoly ∧
          traceNorm (partialTransposeFirst (appendAncillaB φ ρ)) =
            traceNorm (partialTransposeFirst ρ)) ∧
    -- ii) a unitary of Alice
    (∀ U ∈ Matrix.unitaryGroup A ℂ, ∀ ρ : Matrix (A × B) (A × B) ℂ, IsDensityMatrix ρ →
      (partialTransposeFirst ((U ⊗ₖ (1 : Matrix B B ℂ)) * ρ * (U ⊗ₖ (1 : Matrix B B ℂ))ᴴ)).charpoly =
        (partialTransposeFirst ρ).charpoly) ∧
    -- ii) a unitary of Bob
    (∀ V ∈ Matrix.unitaryGroup B ℂ, ∀ ρ : Matrix (A × B) (A × B) ℂ, IsDensityMatrix ρ →
      (partialTransposeFirst (((1 : Matrix A A ℂ) ⊗ₖ V) * ρ * ((1 : Matrix A A ℂ) ⊗ₖ V)ᴴ)).charpoly =
        (partialTransposeFirst ρ).charpoly) ∧
    -- iii) local projections with subselection
    (∀ (PA : ι → Matrix A A ℂ) (PB : ι → Matrix B B ℂ),
      (∀ i, (PA i).IsHermitian ∧ PA i * PA i = PA i) →
      (∀ i, (PB i).IsHermitian ∧ PB i * PB i = PB i) →
      (∀ i j, i ≠ j → PA i ⊗ₖ PB i * (PA j ⊗ₖ PB j) = 0) →
      ∀ ρ : Matrix (A × B) (A × B) ℂ, IsDensityMatrix ρ →
        ∑ i, traceNorm (partialTransposeFirst (PA i ⊗ₖ PB i * ρ * (PA i ⊗ₖ PB i))) =
            traceNorm (partialTransposeFirst (∑ i, PA i ⊗ₖ PB i * ρ * (PA i ⊗ₖ PB i))) ∧
          traceNorm (partialTransposeFirst (∑ i, PA i ⊗ₖ PB i * ρ * (PA i ⊗ₖ PB i))) ≤
            traceNorm (partialTransposeFirst ρ)) ∧
    -- iv) tracing out an ancilla held by Alice
    (∀ ρ : Matrix ((C × A) × B) ((C × A) × B) ℂ, IsDensityMatrix ρ →
      traceNorm (partialTransposeFirst (traceOutAncillaA ρ)) ≤
        traceNorm (partialTransposeFirst ρ)) ∧
    -- iv) tracing out an ancilla held by Bob
    (∀ ρ : Matrix (A × (B × C)) (A × (B × C)) ℂ, IsDensityMatrix ρ →
      traceNorm (partialTransposeFirst (traceOutAncillaB ρ)) ≤
        traceNorm (partialTransposeFirst ρ)) := by sorry

end LogNegMonotone
